"""Official Coq JSON powers: suffix collisions, type guards and CPython output.

Uses installed coqc and the existing built driver; installs nothing.
"""
from pathlib import Path
import argparse,copy,importlib.util,json,subprocess,tempfile
R=Path(__file__).resolve().parents[1]
def arrow(a,b):return dict(what='type:arrow',left=a,right=b)
def glob(n):return dict(what='type:glob',name=n,args=[])
def entries(module):
 for d in module['declarations']:
  if d.get('what')=='decl:fixgroup':yield from d['fixlist']
  else:yield d
def rename(node,old,new):
 if isinstance(node,dict):return {k:(new if k=='name'and v==old else rename(v,old,new))for k,v in node.items()}
 if isinstance(node,list):return [rename(v,old,new)for v in node]
 return node
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--binary',type=Path,default=R/'ocaml/_build/default/driver/main.exe');ap.add_argument('--module',type=Path);args=ap.parse_args();binary=args.binary.resolve();names=['power_name_real','power_name_zero','power_name_one','power_name_four'];checks=[]
 with tempfile.TemporaryDirectory(prefix='coq2py-power-names-')as tmp:
  tmp=Path(tmp);subprocess.run(['coqc',str(R/'examples/PowerNames.v')],cwd=tmp,check=True,capture_output=True,text=True)
  module=json.loads((tmp/'power_names.json').read_text());real_type=arrow(glob('r'),arrow(glob('nat'),glob('r')));powers=[d['name']for d in entries(module)if d.get('type')==real_type and d.get('name','').rstrip('0123456789')=='pow'];assert len(powers)==1,powers;old=powers[0]
  def batch(j,tag,accepted,targets=names):
   path=tmp/(tag+'.json');path.write_text(json.dumps(j));out=tmp/tag;out.mkdir();cmd=[str(binary),'--batch','--module',str(path),'--out',str(out),'--source','PowerNames.v','--commit','regression','--date','2026-12-19',*targets];p=subprocess.run(cmd,capture_output=True,text=True)
   if accepted:
    assert p.returncode==0,(tag,p.stdout,p.stderr)
    checked=subprocess.run([*cmd[:2],'--check',*cmd[2:]],capture_output=True,text=True);assert checked.returncode==0,(tag,checked.stdout,checked.stderr)
    for name,power in zip(names,[2,0,1,4]):
     spec=importlib.util.spec_from_file_location(tag+'_'+name,out/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);f=getattr(m,name)
     for x in(-3.,-0.,.5,2.,5.):assert f(x)==x**power,(tag,name,x,f(x))
   else:assert p.returncode!=0 and all(not(out/(n+'.py')).exists()for n in targets),(tag,p.stdout,p.stderr)
   checks.append(tag)
  batch(module,'official',True)
  for new in('pow','pow0','pow17'):batch(rename(rename(module,new,'displaced_'+new),old,new)if new!=old else module,'renamed_'+new,True)
  for label,typ in [('nat',arrow(glob('nat'),arrow(glob('nat'),glob('nat')))),('positive',arrow(glob('positive'),arrow(glob('positive'),glob('positive')))),('real_exponent',arrow(glob('r'),arrow(glob('r'),glob('r'))))]:
   m=copy.deepcopy(module)
   for d in entries(m):
    if d.get('name')==old:d['type']=typ
   batch(m,'wrong_type_'+label,False)
  missing=copy.deepcopy(module)
  for d in missing['declarations']:
   if d.get('what')=='decl:fixgroup':d['fixlist']=[v for v in d['fixlist']if v.get('name')!=old]
  batch(missing,'missing_declaration',False)
  batch(module,'variable_exponent',False,['power_name_variable'])
  print(json.dumps(dict(passed=True,official_real_power_name=old,cases=checks,checks=len(checks),runtime_values=80)))
