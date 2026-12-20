"""Typed real powers must remain intrinsic across linked helper bodies."""
from pathlib import Path
import argparse, copy, importlib.util, json, subprocess, tempfile
from check_power_names import entries, rename, arrow, glob
R = Path(__file__).resolve().parents[1]
if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--binary', type=Path, default=R/'ocaml/_build/default/driver/main.exe')
    args = ap.parse_args()
    checks = []
    with tempfile.TemporaryDirectory(prefix='coq2py-power-closure-') as tmp:
        tmp = Path(tmp)
        subprocess.run(['coqc', str(R/'examples/PowerClosure.v')], cwd=tmp, check=True, capture_output=True)
        module = json.loads((tmp/'power_closure.json').read_text())
        signature = arrow(glob('r'), arrow(glob('nat'), glob('r')))
        powers = [d['name'] for d in entries(module) if d.get('type') == signature and d.get('name','').rstrip('0123456789') == 'pow']
        assert len(powers) == 1, powers
        old = powers[0]
        def batch(data, tag, accepted, target='power_closure_linked'):
            path = tmp/(tag+'.json')
            path.write_text(json.dumps(data))
            out = tmp/tag
            out.mkdir()
            cmd = [str(args.binary.resolve()), '--batch', '--module', str(path), '--out', str(out), target]
            result = subprocess.run(cmd, capture_output=True, text=True)
            if accepted:
                assert result.returncode == 0, (tag, result.stdout, result.stderr)
                subprocess.run([*cmd[:2], '--check', *cmd[2:]], check=True, capture_output=True)
                spec = importlib.util.spec_from_file_location(tag, out/(target+'.py'))
                m = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(m)
                for x in (-3., -0., .5, 2., 5.):
                    want = x**3 + (0 if target == 'power_closure_cube' else 1)
                    assert getattr(m,target)(x) == want
            else:
                assert result.returncode != 0 and not (out/(target+'.py')).exists(), (tag,result.stdout,result.stderr)
            checks.append(tag)
        batch(module, 'direct', True, 'power_closure_cube')
        batch(module, 'linked', True)
        batch(rename(module, old, 'pow17'), 'renamed_linked', True)
        for label, typ in [('nat', arrow(glob('nat'),arrow(glob('nat'),glob('nat')))),
                           ('positive', arrow(glob('positive'),arrow(glob('positive'),glob('positive'))))]:
            altered = copy.deepcopy(module)
            for d in entries(altered):
                if d.get('name') == old:
                    d['type'] = typ
            batch(altered, 'wrong_type_'+label, False)
        missing = copy.deepcopy(module)
        for d in missing['declarations']:
            if d.get('what') == 'decl:fixgroup':
                d['fixlist'] = [x for x in d['fixlist'] if x.get('name') != old]
        batch(missing, 'missing_declaration', False)
        batch(module, 'variable_exponent', False, 'power_closure_variable')
    print(json.dumps(dict(passed=True,cases=checks,runtime_values=15,batch_check_passed=True)))
