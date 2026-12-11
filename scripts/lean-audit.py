#!/usr/bin/env python3
"""Rebuild, audit actual kernel declarations, and export proof dependencies.

Usage: python3 scripts/lean-audit.py
Optional environment LEAN_BIN_DIR points to a matching toolchain's bin.
Requires the pinned dependencies (see docs/LEAN-QUICKSTART.md).
"""
from pathlib import Path
import subprocess,os,json,hashlib,sys,datetime,tomllib,shutil
# Machine reports and redirected console output use UTF-8 on every platform.
for stream in (sys.stdout,sys.stderr):
 if hasattr(stream,'reconfigure'):stream.reconfigure(encoding='utf-8')
ROOT=Path(__file__).resolve().parents[1]
REPORTS=ROOT/'reports'; LEAN=ROOT/'lean'
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def write_json(path,value):
 temp=path.with_suffix(path.suffix+'.tmp')
 temp.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
 temp.replace(path)
def executable(name):
 resolved=shutil.which(name,path=env.get('PATH'))
 if resolved is None:raise SystemExit(f'Required executable not found on PATH: {name}')
 return resolved
def run(cmd,log):
 cmd=[executable(cmd[0]),*cmd[1:]]
 p=subprocess.run(cmd,cwd=LEAN,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True, encoding='utf-8')
 (REPORTS/log).write_text(p.stdout, encoding='utf-8', newline='\n')
 print(p.stdout[-1200:])
 if p.returncode:
  write_json(REPORTS/'lean-last-attempt.json',{'started_at':started,'finished_at':now(),
    'status':'failed','command':cmd,'exit_code':p.returncode,'log':log})
  raise SystemExit(f'{cmd} failed ({p.returncode}); see reports/{log}')
 return p
def source_hashes():
 return {p.relative_to(LEAN).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
   for p in sorted(LEAN.rglob('*.lean')) if '.lake' not in p.parts} | {
   n:hashlib.sha256((LEAN/n).read_bytes()).hexdigest()
   for n in ['lean-toolchain','lakefile.toml','lake-manifest.json']}
def audit_input_hashes():
 return {p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
   for p in [ROOT/'scripts/lean-inventory.py',ROOT/'scripts/lean-audit.py',ROOT/'scripts/lean-generate-torus.py',ROOT/'scripts/cap-certificates.py',ROOT/'scripts/integer-cap-certificates.py']}
started=now(); env=os.environ.copy()
env['PYTHONIOENCODING']='utf-8';env['PYTHONUTF8']='1'
if env.get('LEAN_BIN_DIR'):env['PATH']=env['LEAN_BIN_DIR']+os.pathsep+env.get('PATH','')
REPORTS.mkdir(parents=True,exist_ok=True)
try:
 write_json(REPORTS/'lean-last-attempt.json',{'started_at':started,'status':'running'})
 initial_source_hashes=source_hashes()
 initial_audit_hashes=audit_input_hashes()
 declared_mathlib=next(r['rev'] for r in tomllib.loads((LEAN/'lakefile.toml').read_text(encoding='utf-8'))['require'] if r['name']=='mathlib')
 locked_packages=json.loads((LEAN/'lake-manifest.json').read_text(encoding='utf-8'))['packages']
 expected_mathlib=next(r['rev'] for r in locked_packages if r['name']=='mathlib')
 if declared_mathlib!=expected_mathlib:raise SystemExit('mathlib requirement and lock file disagree')
 mathlib_dir=LEAN/'.lake/packages/mathlib'
 git_exe=executable('git')
 actual_mathlib=subprocess.check_output([git_exe,'rev-parse','HEAD'],cwd=mathlib_dir,text=True, encoding='utf-8').strip()
 tracked_changes=subprocess.check_output([git_exe,'status','--porcelain','--untracked-files=no'],cwd=mathlib_dir,text=True, encoding='utf-8').strip()
 if actual_mathlib!=expected_mathlib or tracked_changes:
  write_json(REPORTS/'lean-last-attempt.json',{'started_at':started,'finished_at':now(),
    'status':'failed','reason':'mathlib checkout does not match the clean pinned revision',
    'expected_commit':expected_mathlib,'actual_commit':actual_mathlib,'tracked_changes':tracked_changes})
  raise SystemExit('Refusing to certify a different or modified mathlib checkout')
 toolchain_output=run(['lake','env','lean','--version'],'lean-toolchain.log').stdout.strip()
 expected_lean=(LEAN/'lean-toolchain').read_text(encoding='utf-8').strip().split(':v')[-1]
 if f'Lean (version {expected_lean},' not in toolchain_output:
  raise SystemExit(f'Lean toolchain mismatch: {toolchain_output}')
 subprocess.run([sys.executable,str(ROOT/'scripts/lean-inventory.py')],check=True,env=env)
 run(['lake','build'],'lean-build.log')
 run(['lake','env','lean','Audit.lean'],'lean-axioms.log')
 selected=json.loads((REPORTS/'lean-selected.json').read_text(encoding='utf-8'))
 raw=json.loads((REPORTS/'lean-environment.json').read_text(encoding='utf-8'))
 if not raw['all_passed']:raise SystemExit('Kernel axiom audit failed')
 if raw['lean_version']!=expected_lean:raise SystemExit('Elaborator version disagrees with lock file')
 byname={d['declaration']:d for d in raw['declarations']}
 catalog=[]
 for row in selected:
  d=byname[row['declaration']]
  if d['kind']!=row['kind']:
   raise SystemExit(f"Inventory/kernel kind disagreement for {row['declaration']}: {row['kind']} vs {d['kind']}")
  text=(LEAN/row['source']).read_bytes()
  r=dict(row,**{k:d[k] for k in ['kind','statement','axioms','axiom_whitelist_passed','has_proof_body']})
  r.update(status='verified',source_sha256=hashlib.sha256(text).hexdigest(),
           type_dependencies=d['type_dependencies'],proof_dependencies=d['proof_dependencies'])
  catalog.append(r)
 (REPORTS/'lean-catalog.json').write_text(json.dumps(catalog,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
 names={r['declaration'] for r in catalog}
 helpers=raw.get('supporting_constants',[])
 nodes={r['declaration']:{'id':r['declaration'],'label':r['declaration'].split('.')[-1],
        'origin':r['origin'],'kind':r['kind'],'module':r['module'],'knowledge_ids':r['knowledge_ids'],
        'external':False} for r in catalog}
 for h in helpers:
  source=h['source_module']
  nodes[h['declaration']]={'id':h['declaration'],'label':h['declaration'].split('.')[-1],
    'origin':'project-generated','source_module':source,'external':False}
 edges=[]
 for r in [*catalog,*helpers]:
  for kind,key in [('type','type_dependencies'),('proof','proof_dependencies')]:
   for dep in r[key]:
    if dep==r['declaration']:continue
    if dep not in nodes:
     nodes[dep]={'id':dep,'label':dep.split('.')[-1],
       'origin':'project-generated' if dep.startswith('TopoAtlas.') else 'lean-or-mathlib',
       'external':dep not in names}
    edges.append({'source':r['declaration'],'target':dep,'kind':kind})
 graph={'schema_version':'1.0','method':raw['method'],
        'edge_direction':'dependent-to-dependency','scope':'Direct constants in elaborated types and proof terms, including generated project helpers. Project closures stop at external library leaves; transitive kernel axiom closure is unrestricted.',
        'nodes':list(nodes.values()),'edges':edges}
 (REPORTS/'lean-dependencies.json').write_text(json.dumps(graph,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
 final_source_hashes=source_hashes()
 final_audit_hashes=audit_input_hashes()
 if final_source_hashes!=initial_source_hashes or final_audit_hashes!=initial_audit_hashes:
  raise SystemExit('Project sources or audit inputs changed during verification; rerun on a stable checkout')
 final_mathlib=subprocess.check_output([git_exe,'rev-parse','HEAD'],cwd=mathlib_dir,text=True, encoding='utf-8').strip()
 final_tracked_changes=subprocess.check_output([git_exe,'status','--porcelain','--untracked-files=no'],cwd=mathlib_dir,text=True, encoding='utf-8').strip()
 if final_mathlib!=actual_mathlib or final_tracked_changes:
  raise SystemExit('Mathlib checkout changed during verification; refusing stale dependency evidence')
 report={'started_at':started,'finished_at':now(),'lean_version':raw['lean_version'],
  'status':'verified','lean_toolchain_output':toolchain_output,
  'mathlib_commit':actual_mathlib,'mathlib_tracked_checkout_clean':not tracked_changes,
  'build_exit_code':0,'audit_exit_code':0,'explicit_declarations':len(catalog),
  'theorems':sum(r['kind']=='theorem' for r in catalog),
  'definitions':sum(r['kind']=='definition' for r in catalog),
  'inductives':sum(r['kind']=='inductive' for r in catalog),
  'structures':sum(r['kind']=='structure' for r in catalog),
  'mathlib_reuse_bridges':sum(r['origin']=='mathlib-reuse' for r in catalog),
  'project_authored_declarations':sum(r['origin']=='project-new' for r in catalog),
  'core_declarations':sum(r.get('role')=='core' for r in catalog),
  'axiom_whitelist':['propext','Classical.choice','Quot.sound'],
  'all_axioms_within_whitelist':all(r['axiom_whitelist_passed'] for r in catalog),
  'project_supporting_constants':len(helpers),'dependency_nodes':len(nodes),'dependency_edges':len(edges),'source_sha256':final_source_hashes,
  'audit_inputs_sha256':final_audit_hashes,
  'inputs_unchanged_during_audit':True,
  'runtime_platform':sys.platform,'report_encoding':'utf-8','path_key_convention':'posix-relative',
  'counting_note':'Counts of explicitly authored named declarations, not automatically generated projections, not a claim of school acceptance or new mathematical theorems.'}
 (REPORTS/'lean-verification.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
 write_json(REPORTS/'lean-last-attempt.json',{'started_at':started,'finished_at':report['finished_at'],
  'status':'verified','build_exit_code':0,'audit_exit_code':0})
 print(json.dumps({k:v for k,v in report.items() if k!='source_sha256'},ensure_ascii=False,indent=2))
except BaseException as error:
 # Preserve a detailed subprocess failure if one was already recorded.
 try:
  last=json.loads((REPORTS/'lean-last-attempt.json').read_text(encoding='utf-8'))
 except (FileNotFoundError,json.JSONDecodeError):
  last={}
 if last.get('started_at')!=started or last.get('status')!='failed':
  write_json(REPORTS/'lean-last-attempt.json',{'started_at':started,'finished_at':now(),
    'status':'failed','reason':f'{type(error).__name__}: {error}'})
 raise
