"""Official Coq <= decisions, equality edges and existing comparison regressions."""
from pathlib import Path
import argparse,copy,importlib.util,json,subprocess,tempfile
R=Path(__file__).resolve().parents[1]
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--binary',type=Path,default=R/'ocaml/_build/default/driver/main.exe');a=ap.parse_args()
    names=['comparison_le_flag','comparison_le_branch','comparison_lt_flag','comparison_eq_flag','comparison_integer_le',
           'comparison_linked_le','comparison_linked_lt','comparison_linked_eq','comparison_le_alias']
    with tempfile.TemporaryDirectory(prefix='coq2py-real-comparisons-')as tmp:
        tmp=Path(tmp);subprocess.run(['coqc',str(R/'examples/RealComparisons.v')],cwd=tmp,check=True,capture_output=True,text=True)
        out=tmp/'generated';out.mkdir()
        cmd=[str(a.binary.resolve()),'--batch','--module',str(tmp/'real_comparisons.json'),'--out',str(out),
             '--source','RealComparisons.v','--commit','regression','--date','2026-12-20',*names]
        subprocess.run(cmd,check=True,capture_output=True,text=True)
        subprocess.run([*cmd[:2],'--check',*cmd[2:]],check=True,capture_output=True,text=True)
        expected=[lambda x,y:float(x<=y),lambda x,y:x+2*y if x<=y else x-y,
                  lambda x,y:float(x<y),lambda x,y:float(x==y),lambda x,y:x<=y,
                  lambda x,y:x*x+1 if x<=y else y*y+1,lambda x,y:x*x+1 if x<y else y*y+1,
                  lambda x,y:x*x+1 if x==y else y*y+1,lambda x,y:x<=y]
        count=0
        for name,reference in zip(names,expected):
            spec=importlib.util.spec_from_file_location(name,out/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);f=getattr(m,name)
            values=(-7,-1,0,1,5,9)if name=='comparison_integer_le'else(-7.,-1.,-0.,0.,.5,5.,9.)
            for x in values:
                for y in values:
                    got,want=f(x,y),reference(x,y)
                    assert got==want and type(got)is type(want),(name,x,y,got,want);count+=1
        module=json.loads((tmp/'real_comparisons.json').read_text());name_cases=[]
        def rename(node,old,new):
            if isinstance(node,dict):return{k:(new if k=='name'and v==old else rename(v,old,new))for k,v in node.items()}
            if isinstance(node,list):return[rename(v,old,new)for v in node]
            return node
        for old,target,reference in [('rle_dec','comparison_linked_le',expected[5]),('rlt_dec','comparison_linked_lt',expected[6]),('req_dec_T','comparison_linked_eq',expected[7])]:
            assert any(d.get('name')==old for d in module['declarations']),old
            path=tmp/(old+'17.json');path.write_text(json.dumps(rename(module,old,old+'17')));dest=tmp/(old+'17');dest.mkdir()
            subprocess.run([str(a.binary.resolve()),'--batch','--module',str(path),'--out',str(dest),target],check=True,capture_output=True,text=True)
            spec=importlib.util.spec_from_file_location(old,dest/(target+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);f=getattr(m,target)
            for x,y in[(-1.,0.),(0.,0.),(1.,0.),(5.,5.)]:assert f(x,y)==reference(x,y);count+=1
            name_cases.append(old+'17')
        for label in('wrong_type','missing_declaration'):
            changed=copy.deepcopy(module)
            if label=='missing_declaration':changed['declarations']=[d for d in changed['declarations']if d.get('name')!='rle_dec']
            else:
                for d in changed['declarations']:
                    if d.get('name')=='rle_dec':
                        d['type']['left']={'what':'type:glob','name':'z','args':[]}
                        d['type']['right']['left']={'what':'type:glob','name':'z','args':[]}
            path=tmp/(label+'.json');path.write_text(json.dumps(changed));dest=tmp/label;dest.mkdir()
            p=subprocess.run([str(a.binary.resolve()),'--batch','--module',str(path),'--out',str(dest),'comparison_linked_le'],capture_output=True,text=True)
            assert p.returncode!=0 and not(dest/'comparison_linked_le.py').exists(),(label,p.stdout,p.stderr)
            name_cases.append(label)
        print(json.dumps(dict(passed=True,exports=len(names),runtime_checks=count,official_JSON=True,batch_check_passed=True,name_and_type_cases=name_cases)))
