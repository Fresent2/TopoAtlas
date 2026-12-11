import TopoAtlas
import Lean
import Lean.Util.CollectAxioms

/-!
# TopoAtlas machine audit

Run `lake env lean Audit.lean` from the `lean` directory. Input is the explicit
review inventory in ../reports/lean-selected.json. Dependency edges are
extracted from elaborated constant types and kernel proof terms, not from
source-text searches. Axiom dependencies are transitive.
-/

open Lean Elab Command

private def jsonNames (ns : Array Name) : Json :=
  toJson ((ns.toList.map Name.toString).mergeSort (· ≤ ·))

elab "#atlas_export" inventory:str output:str : command => do
  let content ← IO.FS.readFile inventory.getString
  let parsed ← match Json.parse content with
    | .ok j => pure j
    | .error e => throwError "Invalid inventory JSON: {e}"
  let rows ← match parsed.getArr? with
    | .ok a => pure a
    | .error e => throwError "Expected inventory array: {e}"
  let env ← getEnv
  let mut result : Array Json := #[]
  let mut bad : Array String := #[]
  for row in rows do
    let decl ← match row.getObjValAs? String "declaration" with
      | .ok s => pure s
      | .error e => throwError "Missing declaration: {e}"
    let name := decl.toName
    let some info := env.find? name | throwError "Unresolved inventory declaration: {decl}"
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun a =>
      !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
    if !unexpected.isEmpty then
      bad := bad.push decl
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "structure"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    if kind == "opaque" || kind == "axiom" then
      bad := bad.push decl
    let statement ← liftTermElabM <| Meta.ppExpr info.type
    let proofRefs := match info.value? with
      | some value => value.getUsedConstants
      | none => #[]
    result := result.push <| Json.mkObj [
      ("declaration", toJson decl),
      ("kind", toJson kind),
      ("statement", toJson statement.pretty),
      ("type_dependencies", jsonNames info.type.getUsedConstants),
      ("proof_dependencies", jsonNames proofRefs),
      ("axioms", jsonNames axioms),
      ("axiom_whitelist_passed", toJson unexpected.isEmpty),
      ("has_proof_body", toJson info.value?.isSome)
    ]
  let artifact := Json.mkObj [
    ("schema_version", toJson "1.0"),
    ("method", toJson "Lean elaborated declaration type and proof-term constant traversal"),
    ("axiom_method", toJson "Lean.collectAxioms (transitive, kernel environment)"),
    ("lean_version", toJson Lean.versionString),
    ("module", toJson "TopoAtlas"),
    ("declarations", Json.arr result),
    ("all_passed", toJson bad.isEmpty)
  ]
  IO.FS.writeFile output.getString artifact.pretty
  if !bad.isEmpty then
    throwError "Axiom/definition audit failed: {bad}"
  logInfo m!"Exported and audited {result.size} declarations to {output.getString}."

#atlas_export "../reports/lean-selected.json" "../reports/lean-environment.json"

#print axioms TopoAtlas.ThreeTerm.ChainMap.homotopic_induce_same_map
#print axioms TopoAtlas.Cohomology.DifferentialRing.product_representative_independent
#print axioms TopoAtlas.Homotopy.DoubleComposition.horizontal_commutative
#print axioms TopoAtlas.Homotopy.higher_homotopy_commutative
#print axioms TopoAtlas.CechOne.class_gauge_invariant
#print axioms TopoAtlas.Examples.mobius_class_nontrivial
#print axioms TopoAtlas.Duality.intersection_nondegenerate

#print axioms TopoAtlas.Cohomology.LowDegree.leibniz11
#print axioms TopoAtlas.Cohomology.LowDegree.cup_respects_cohomology
#print axioms TopoAtlas.Cohomology.LowDegree.SkeletonMap.cup_naturality
#print axioms TopoAtlas.Cohomology.TorusExample.alpha_cup_beta_nonzero

#print axioms TopoAtlas.Cohomology.TorusExample.h1Equiv
#print axioms TopoAtlas.Cohomology.TorusExample.h2Equiv
#print axioms TopoAtlas.Cohomology.TorusExample.cupPairing_nondegenerate
#print axioms TopoAtlas.Cohomology.TorusExample.alpha_cup_beta_generator

#print axioms TopoAtlas.SingularDiscrete.higher_isZero
#print axioms TopoAtlas.SingularDiscrete.pointH0Iso
#print axioms TopoAtlas.OrientationGauge.class_gauge_invariant
#print axioms TopoAtlas.OrientationGauge.class_zero_iff_positive_frames

#print axioms TopoAtlas.Cohomology.General.leibniz
#print axioms TopoAtlas.Cohomology.General.cup_respects_cohomology
#print axioms TopoAtlas.Cohomology.General.h0_class_eq_iff
#print axioms TopoAtlas.Cohomology.General.cupClass_associative
#print axioms TopoAtlas.Cohomology.General.ComplexMap.cup_naturality
#print axioms TopoAtlas.Cohomology.Comparison.cup_comparison

#print axioms TopoAtlas.Cohomology.TorusBridge.general_cup_coordinates
#print axioms TopoAtlas.Cohomology.General.cupOne_homotopy
#print axioms TopoAtlas.Cohomology.General.cupClass_graded_commutative

#print axioms TopoAtlas.Cohomology.General.supportedQuotientEquiv
#print axioms TopoAtlas.Cohomology.General.cupBilinear
#print axioms TopoAtlas.Cohomology.TorusBridge.generalH0LinearEquiv
#print axioms TopoAtlas.Cohomology.TorusBridge.generalH1LinearEquiv
#print axioms TopoAtlas.Cohomology.TorusBridge.generalH2LinearEquiv
#print axioms TopoAtlas.Cohomology.TorusBridge.higher_class_eq_zero
#print axioms TopoAtlas.Cohomology.TorusBridge.finiteCupDuality
