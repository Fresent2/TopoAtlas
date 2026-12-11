# TopoAtlas content contract

This is a Chinese mathematical reference work and Lean proof repository. No experimental geometry laboratory or numerical calculator.

## Authoring
Each article lives at `content/entries/ID.md` (UTF-8 Markdown, inline math `$...$`, display math `$$...$$` on separate lines). Each author owns one catalog JSON array under `content/catalog/`.

Entry metadata required:
```
{"id":"FND-001","module":"foundations","title":"链复形","titleEn":"Chain complexes","kind":"definition","level":1,"order":1,"summary":"...","prerequisites":[],"tags":["..."],"proofLevel":"definition","sources":[{"id":"hatcher-at","locator":"Section 2.1","url":"https://pi.math.cornell.edu/~hatcher/AT/ATpage.html"}],"related":[],"formalMappings":[]}
```
Module IDs: foundations, homology, cohomology, homotopy, characteristic, duality.
Article IDs respectively FND-001..., HOM-001..., COH-001..., HTP-001..., CHR-001..., DUA-001...
kind: definition | theorem | example | guide. proofLevel: complete | outline | definition | worked-example | overview.
Cross links: `[[FND-001|链复形]]`, exact ID must exist at final build. Standard hyperlinks for sources.
Figures: `![descriptive alternative text](figures/<module>/<filename>.svg)`; actual file at content/figures/<module>/. Original mathematically exact SVG, no generated images. Width max ~800, readable 16px or larger, accessible title/description.
Use `##` section titles (page title comes from metadata). Each article should have motivation, precise hypotheses, statements, definitions, full proof or explicitly labelled outline, examples/counterexamples, caveats, prerequisites, 1–3 exercises with worked solutions, and precise references as appropriate. Long theorem proofs must not falsely claim completeness. Nontrivial general theorems may be literature statements with proof outlines.

## Quality
Never invent machine verification, citations, source declaration names, or completed research. Mark Lean status unformalized by default. All primary sources must be looked up via available web search. Distinguish pedagogy from actual Lean dependency extraction. No verbatim textbook copying; original explanations and self-contained proofs. No counting paragraphs as separate formal lemmas.

## Iteration 02 evidence

The prerequisite subgraph is acyclic. Other mathematical relationships carry a named type and evidence. Core articles may refer to a formal special case with its stated coefficient ring or geometric model. The register in `content/acceptance-plan.json` groups mathematical results; verified status, source statements and axiom sets are generated from the latest audited Lean environment. Record an open statement, its assumptions and the missing proof when the broader result is pending.
