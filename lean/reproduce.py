"""Build in a separate directory, directly through Lean within lake env."""
from pathlib import Path
import os, sys, hashlib, subprocess, argparse, re
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--replay-all', action='store_true', help='Replay each local module separately')
p.add_argument('--resume', action='store_true', help='Continue a partial build with unchanged inputs and toolchain')
args = p.parse_args()
root = Path(__file__).resolve().parent
os.chdir(root)
def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
for row in Path('manifest.sha256').read_text().splitlines():
    wanted, rel = row.split('  ', 1)
    if digest(rel) != wanted:
        sys.exit('Changed release input ' + rel)
for row in Path('sources.sha256').read_text().splitlines():
    wanted, rel = row.split('  ', 1)
    if Path('overrides',rel).is_file():
        wanted = digest(Path('overrides',rel))
    if digest(Path('.lake/upstream',rel)) != wanted:
        sys.exit('Check upstream input ' + rel)
tool = subprocess.check_output(['lean','--version'],text=True)
if 'version 4.34.1' not in tool:
    sys.exit(tool)
lib = root / '.lake' / 'verified' / digest('manifest.sha256')[:20]
lib.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_PATH'] = str(lib) + os.pathsep + os.pathsep.join(
    str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x)
os.environ['LEAN_NUM_THREADS'] = '1'
def names(file):
    return Path(file).read_text().splitlines()
flags = ['lean','-j1','-DElab.async=false','-DautoImplicit=false']
local = names('build-order.txt')
def build(mods, base, opts):
    for m in mods:
        rel = Path(*m.split('.'))
        out = (lib / rel).with_suffix('.olean')
        seal = out.with_suffix('.success')
        if args.resume and out.exists() and seal.exists() and seal.read_text() == digest(out):
            continue
        out.parent.mkdir(parents=True,exist_ok=True)
        seal.unlink(missing_ok=True)
        print('Compiling',m,flush=True)
        subprocess.run([*flags,*opts,'-o',out,rel.with_suffix('.lean')],cwd=base,check=True)
        seal.write_text(digest(out))
build(names('upstream-order.txt'),root/'.lake/upstream',[])
build(local,root,['-Dlinter.unusedSectionVars=false'])
build(['Submission'],root.parent,[])
for m in ['SemiAudit1045','SolutionAudit1045','UniformizationAudit']:
    report = subprocess.check_output([*flags,m+'.lean'],text=True)
    print(report,flush=True)
    deps = re.findall(r'depends on axioms:\s*\[([^\]]+)\]',report)
    if len(deps)!=3 or any(set(map(str.strip,a.split(','))) != {'propext','Classical.choice','Quot.sound'} for a in deps):
        sys.exit('Inspect axiom dependencies')
for m in local if args.replay_all else ['JSP1045.'+s for s in [
        'ArithAvailability','SemiFinal','MixedFinal','HeckeDimension','Statement','FullSpace','Solution','PinkCuspFinal']]:
    subprocess.run(['leanchecker','-v',m],check=True)
subprocess.run(['leanchecker','-v','Submission'],check=True)
