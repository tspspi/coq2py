"""Constructor-encoded literals: native-int edges, honest rejection, exact real powers."""
from pathlib import Path
import argparse,importlib.util,json,subprocess,tempfile
R=Path(__file__).resolve().parents[1]
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--binary',type=Path,default=R/'ocaml/_build/default/driver/main.exe');a=ap.parse_args()
    accepted={'literal_z_max':4611686018427387903,'literal_z_min_symmetric':-4611686018427387903,
              'literal_real_max':float(4611686018427387903),'literal_real_binary_integer':float(5322786203326800896),
              'literal_real_binary_den':2.**-63}
    rejected=['literal_z_over','literal_z_under','literal_real_over','literal_real_den_over'];checks=[]
    with tempfile.TemporaryDirectory(prefix='coq2py-literal-bounds-')as tmp:
        tmp=Path(tmp);subprocess.run(['coqc',str(R/'examples/LiteralBounds.v')],cwd=tmp,check=True,capture_output=True,text=True)
        for name,want in accepted.items():
            out=tmp/name;out.mkdir();cmd=[str(a.binary.resolve()),'--batch','--module',str(tmp/'literal_bounds.json'),
                '--out',str(out),'--source','LiteralBounds.v','--commit','regression','--date','2026-12-20',name]
            p=subprocess.run(cmd,capture_output=True,text=True);assert p.returncode==0,(name,p.stdout,p.stderr)
            subprocess.run([*cmd[:2],'--check',*cmd[2:]],check=True,capture_output=True,text=True)
            s=importlib.util.spec_from_file_location(name,out/(name+'.py'));m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
            got=getattr(m,name)(0 if name.startswith('literal_z_')else 0.)
            assert got==want and type(got)is type(want),(name,got,want);checks.append(name)
        for name in rejected:
            out=tmp/name;out.mkdir();p=subprocess.run([str(a.binary.resolve()),'--batch','--module',str(tmp/'literal_bounds.json'),
                '--out',str(out),name],capture_output=True,text=True)
            assert p.returncode!=0 and not(out/(name+'.py')).exists(),(name,p.stdout,p.stderr)
            checks.append(name)
    print(json.dumps(dict(passed=True,cases=checks,accepted=len(accepted),rejected=len(rejected),
                         scope='Constructor-encoded integers only on64-bit native-int backend; no unbounded arithmetic or other JSON parser claim')))
