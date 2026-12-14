"""Audit project and B imports down to the pinned Mathlib boundary."""
from pathlib import Path
import hashlib,json,re,subprocess
p=Path('.lake/packages')
pkgs=json.load(open('lake-manifest.json'))['packages']
for d in pkgs:
 path=p/d['name']
 sha=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
 assert sha==d['rev'],d['name']
 subprocess.run(['git','-C',str(path),'diff','--exit-code','HEAD','--','*.lean','lean-toolchain','lakefile.*'],check=True)
 print(d['name'],sha)
done=set()
def go(name):
 if name in done or name.split('.')[0] in {'Mathlib','Lean','Std','Init','Batteries'}:return
 assert name!='Challenge'
 done.add(name)
 src=Path(*name.split('.')).with_suffix('.lean')
 if not src.is_file():src=p/'pan_arabica_757'/src
 code=src.read_text()
 print(hashlib.sha256(src.read_bytes()).hexdigest(),name)
 clean=re.sub('/-.*?-/|--[^\n]*','',code,flags=re.S)
 assert not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx)\b',clean),src
 for s in re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',clean):go(s)
go('JSP621')
assert 'Formal757' in done and 'OPL.Erdos757.FiveNinths' in done
assert all('JSP621.'+x.stem in done for x in Path('JSP621').glob('*.lean'))
print('Local modules and B',len(done),'B',sum(not x.startswith(('JSP621','OPL.')) for x in done))
ax=Path('verification/axioms.log').read_text()
assert not any(x in ax for x in ['error:', 'sorryAx','ofReduceBool'])
dep=re.findall(r'depends on axioms: \[(.*?)\]',ax)
assert len(dep)+ax.count('does not depend on any axioms')==Path('scripts/Check.lean').read_text().count('#print axioms')
assert all(set(x.split(', '))<={'propext','Classical.choice','Quot.sound'} for x in dep)
print('Axiom reports checked:',len(dep)+ax.count('does not depend on any axioms'))
