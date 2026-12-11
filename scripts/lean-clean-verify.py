#!/usr/bin/env python3
"""Independently rebuild project Lean sources and test fail-closed audit behavior.

Pinned dependency oleans are reused; project oleans are never copied. Fixtures
with intentionally invalid trust status are created only in an isolated
throwaway directory. They never enter the release's lean/ source tree.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,os,shutil,subprocess,sys,tempfile,time

# Machine reports and redirected console output use UTF-8 on every platform.
for stream in (sys.stdout,sys.stderr):
 if hasattr(stream,'reconfigure'):stream.reconfigure(encoding='utf-8')
ROOT=Path(__file__).resolve().parents[1]
REPORTS=ROOT/'reports'
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,obj):p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+'\n', encoding='utf-8', newline='\n')
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--keep-stage',action='store_true',help='Keep isolated diagnostic tree after verification')
 args=parser.parse_args()
 baseline=json.loads((REPORTS/'lean-verification.json').read_text(encoding='utf-8'))
 assert baseline['status']=='verified'
 for name,digest in baseline['source_sha256'].items():
  assert sha(ROOT/'lean'/name)==digest,f'Stale baseline source: {name}'
 for name,digest in baseline['audit_inputs_sha256'].items():
  assert sha(ROOT/name)==digest,f'Stale baseline audit input: {name}'
 stage=Path(tempfile.mkdtemp(prefix='topoatlas-lean-independent-'))
 started=now()
 report={'started_at':started,'status':'running','baseline_finished_at':baseline['finished_at'],
  'script_sha256':sha(Path(__file__)),'source_sha256':baseline['source_sha256'],
  'dependency_cache_reused':True,'runtime_platform':sys.platform,'report_encoding':'utf-8',
  'dependency_cache_note':'Only pinned dependency packages and their cached oleans are reused; all project modules are rebuilt in a new tree.'}
 save(REPORTS/'lean-independent-verification.json',report)
 env=os.environ.copy()
 env['PYTHONIOENCODING']='utf-8';env['PYTHONUTF8']='1'
 if env.get('LEAN_BIN_DIR'):env['PATH']=env['LEAN_BIN_DIR']+os.pathsep+env.get('PATH','')
 def run(cmd,log,cwd=None):
  resolved=shutil.which(cmd[0],path=env.get('PATH'))
  if resolved is None:raise RuntimeError(f'Required executable not found on PATH: {cmd[0]}')
  cmd=[resolved,*cmd[1:]]
  with (REPORTS/log).open('w', encoding='utf-8', newline='\n') as out:
   p=subprocess.run(cmd,cwd=cwd or stage/'lean',env=env,stdout=out,stderr=subprocess.STDOUT,text=True, encoding='utf-8')
  return p.returncode,(REPORTS/log).read_text(encoding='utf-8')
 try:
  (stage/'lean/.lake').mkdir(parents=True)
  (stage/'scripts').mkdir();(stage/'reports').mkdir()
  for name in baseline['source_sha256']:
   target=stage/'lean'/name;target.parent.mkdir(parents=True,exist_ok=True)
   shutil.copy2(ROOT/'lean'/name,target)
  for name in baseline['audit_inputs_sha256']:
   shutil.copy2(ROOT/name,stage/name)
  packages=stage/'lean/.lake/packages'
  cache=(ROOT/'lean/.lake/packages').resolve()
  if os.name=='nt':
   shell=shutil.which('pwsh') or shutil.which('powershell')
   linkenv=dict(env,TOPOATLAS_LINK=str(packages),TOPOATLAS_DEP_CACHE=str(cache))
   subprocess.run([shell,'-NoProfile','-Command',"$ErrorActionPreference='Stop'; New-Item -ItemType Junction -Path $env:TOPOATLAS_LINK -Target $env:TOPOATLAS_DEP_CACHE | Out-Null"],env=linkenv,check=True)
  else:packages.symlink_to(cache,target_is_directory=True)
  report['project_cache_empty_before_build']=not (stage/'lean/.lake/build').exists()
  assert report['project_cache_empty_before_build']
  print('Independent stage created; no project build cache copied.',flush=True)
  code,_=run([sys.executable,str(stage/'scripts/lean-audit.py')],'lean-independent-audit-run.log',stage)
  assert code==0,'Independent build/audit failed; inspect lean-independent-audit-run.log'
  independent=json.loads((stage/'reports/lean-verification.json').read_text(encoding='utf-8'))
  assert independent['source_sha256']==baseline['source_sha256'],'Independent source digests differ'
  assert independent['audit_inputs_sha256']==baseline['audit_inputs_sha256'],'Independent audit script digests differ'
  assert independent['all_axioms_within_whitelist']
  for name in ['lean-build.log','lean-axioms.log','lean-toolchain.log']:
   shutil.copy2(stage/'reports'/name,REPORTS/name.replace('lean-','lean-independent-',1))
  original=json.loads((REPORTS/'lean-catalog.json').read_text(encoding='utf-8'))
  rebuilt=json.loads((stage/'reports/lean-catalog.json').read_text(encoding='utf-8'))
  def signature(rows):
   return {r['declaration']:{k:r[k] for k in ['kind','statement','source_sha256','axioms','type_dependencies','proof_dependencies']} for r in rows}
  assert signature(original)==signature(rebuilt),'Rebuilt declarations or dependencies disagree with release catalog'
  report.update(project_rebuild_exit_code=0,independent_audit_exit_code=0,
    independent_finished_at=independent['finished_at'],explicit_declarations=independent['explicit_declarations'],
    source_hashes_match=True,statements_axioms_dependencies_match=True,
    mathlib_commit=independent['mathlib_commit'],lean_version=independent['lean_version'])
  print(f"Independently rebuilt and audited {len(rebuilt)} declarations; all signatures and dependencies match.",flush=True)
  tests=[]
  # Reuse the production metaprogram verbatim; only inventory and test declaration change.
  header=(stage/'lean/Audit.lean').read_text(encoding='utf-8').split('\n#atlas_export ',1)[0]
  cases=[
    ('sorry','theorem TopoAtlasAuditFixture.unfinished : True := by sorry','TopoAtlasAuditFixture.unfinished','sorryAx'),
    ('new-axiom','axiom TopoAtlasAuditFixture.untrusted : False','TopoAtlasAuditFixture.untrusted','TopoAtlasAuditFixture.untrusted'),
    ('opaque','opaque TopoAtlasAuditFixture.hidden : True := True.intro','TopoAtlasAuditFixture.hidden',None),
    ('missing-declaration','','TopoAtlasAuditFixture.doesNotExist',None)]
  for label,declaration,name,unexpected in cases:
   fixture=stage/'lean/TrustFixture.lean'
   fixture.write_text(header+'\n'+declaration+'\n#atlas_export "../reports/negative-selected.json" "../reports/negative-environment.json"\n', encoding='utf-8', newline='\n')
   save(stage/'reports/negative-selected.json',[{'declaration':name}])
   output=stage/'reports/negative-environment.json'
   output.unlink(missing_ok=True)
   code,text=run(['lake','env','lean','TrustFixture.lean'],f'lean-negative-{label}.log')
   assert code!=0,f'Audit accepted invalid fixture: {label}'
   data=json.loads(output.read_text(encoding='utf-8')) if output.exists() else None
   if label=='missing-declaration':assert 'Unresolved inventory declaration' in text
   else:
    assert data and data['all_passed'] is False
    if unexpected:assert unexpected in data['declarations'][0]['axioms']
    if label=='opaque':assert data['declarations'][0]['kind']=='opaque'
   tests.append({'case':label,'rejected':True,'exit_code':code,
     'unexpected_axioms':data['declarations'][0]['axioms'] if data else [],
     'log':f'lean-negative-{label}.log'})
   print(f'Negative audit rejected {label} as expected.',flush=True)
  (stage/'lean/TrustFixture.lean').unlink()
  # A mismatched requirement/manifest must fail before any build.
  lock=stage/'lean/lakefile.toml';old=lock.read_text(encoding='utf-8')
  lock.write_text(old.replace(baseline['mathlib_commit'],'0'*40), encoding='utf-8', newline='\n')
  try:
   code,text=run([sys.executable,str(stage/'scripts/lean-audit.py')],'lean-negative-lock-mismatch.log',stage)
   last=json.loads((stage/'reports/lean-last-attempt.json').read_text(encoding='utf-8'))
   assert code!=0 and last['status']=='failed' and 'disagree' in last.get('reason','')
   tests.append({'case':'lock-mismatch','rejected':True,'exit_code':code,'last_attempt_status':last['status'],'log':'lean-negative-lock-mismatch.log'})
  finally:lock.write_text(old, encoding='utf-8', newline='\n')
  print('Negative audit rejected inconsistent mathlib lock and recorded failed state.',flush=True)
  # A heading inventory cannot override the actual kernel declaration kind.
  inventory=stage/'scripts/lean-inventory.py';old=inventory.read_text(encoding='utf-8')
  altered=old.replace("'kind':'theorem' if kind in", "'kind':'definition' if kind in")
  assert altered!=old
  inventory.write_text(altered, encoding='utf-8', newline='\n')
  try:
   code,text=run([sys.executable,str(stage/'scripts/lean-audit.py')],'lean-negative-kind-mismatch.log',stage)
   last=json.loads((stage/'reports/lean-last-attempt.json').read_text(encoding='utf-8'))
   assert code!=0 and last['status']=='failed' and 'kind disagreement' in last.get('reason','')
   tests.append({'case':'inventory-kind-mismatch','rejected':True,'exit_code':code,'last_attempt_status':last['status'],'log':'lean-negative-kind-mismatch.log'})
  finally:inventory.write_text(old, encoding='utf-8', newline='\n')
  print('Negative audit rejected an inventory/kernel kind mismatch.',flush=True)
  # Change a project source only after the initial snapshot has been captured.
  for n in ['lean-toolchain.log','lean-last-attempt.json']:(stage/'reports'/n).unlink(missing_ok=True)
  source=stage/'lean/TopoAtlas.lean';old=source.read_text(encoding='utf-8')
  with (REPORTS/'lean-negative-mid-audit-edit.log').open('w', encoding='utf-8', newline='\n') as out:
   process=subprocess.Popen([sys.executable,str(stage/'scripts/lean-audit.py')],cwd=stage,env=env,stdout=out,stderr=subprocess.STDOUT,text=True, encoding='utf-8')
   deadline=time.monotonic()+60
   while not (stage/'reports/lean-toolchain.log').exists():
    assert process.poll() is None,'Audit ended before source-change fixture could run'
    assert time.monotonic()<deadline,'Timed out waiting for audit source snapshot'
    time.sleep(.05)
   source.write_text(old+'\n-- Isolated negative test: source edited after snapshot.\n', encoding='utf-8', newline='\n')
   code=process.wait()
  source.write_text(old, encoding='utf-8', newline='\n')
  last=json.loads((stage/'reports/lean-last-attempt.json').read_text(encoding='utf-8'))
  assert code!=0 and last['status']=='failed' and 'changed during verification' in last.get('reason','')
  tests.append({'case':'mid-audit-source-edit','rejected':True,'exit_code':code,'last_attempt_status':last['status'],'log':'lean-negative-mid-audit-edit.log'})
  print('Negative audit rejected source modification during verification.',flush=True)
  report.update(status='verified',finished_at=now(),negative_tests=tests,
    all_negative_tests_rejected=all(t['rejected'] for t in tests),
    production_sources_untouched=all(sha(ROOT/'lean'/n)==h for n,h in baseline['source_sha256'].items()))
  assert report['production_sources_untouched']
  save(REPORTS/'lean-independent-verification.json',report)
  print('Independent rebuild and fail-closed audit checks complete.',flush=True)
 except BaseException as error:
  report.update(status='failed',finished_at=now(),reason=f'{type(error).__name__}: {error}')
  save(REPORTS/'lean-independent-verification.json',report)
  raise
 finally:
  if args.keep_stage:print(f'Kept diagnostic stage: {stage}',flush=True)
  else:
   if os.name=='nt' and (stage/'lean/.lake/packages').exists():(stage/'lean/.lake/packages').rmdir()
   shutil.rmtree(stage)
if __name__=='__main__':main()
