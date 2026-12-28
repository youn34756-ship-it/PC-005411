"""Check source coverage, replay outputs, links and the dependency lock."""
from collections import Counter
from pathlib import Path
import re, json
root=Path(__file__).resolve().parent
names=(root/'order.txt').read_text().split()
files=sorted((root/'submission').glob('*.lean'))
assert len(names)==82 and sorted(names)==[f.stem for f in files]
roots=json.loads(re.search('^roots = (.*)$',(root/'lakefile.toml').read_text(),re.M)[1])
assert roots==names
assert (root/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
lock=json.loads((root/'lake-manifest.json').read_text())['packages']
assert next(p['rev'] for p in lock if p['name']=='mathlib')=='56a005855ea17e0b0958f73ec801ae140b0a1679'
expected=[]
for file in files:
    t=file.read_text(encoding='utf8')
    assert not re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|opaque|run_tac|elab|macro|syntax|partial)\b|decide\s*\+native',t),file
    assert not re.search(r'(?m)^\s*(?:private |protected |noncomputable )?(lemma|example|instance|nonrec)\s+',t),file
    ns='Spectrum.Sheets.' if 'namespace Spectrum.Sheets' in t else 'Spectrum.'
    expected.extend(ns+n for n in re.findall(r'^theorem (\w+)',t,re.M))
assert len(expected)==len(set(expected))==273,len(expected)
print('82 sources in both build lists. 273 named theorems. Lean 4.35.0 and Mathlib lock checked.')
for mode in ['check_output','lake_output']:
    log=(root/(mode+'.txt')).read_text(encoding='utf8')
    assert not re.search('sorryAx|warning:|error:',log)
    if mode=='lake_output':
        assert 'Build completed successfully' in log
        assert sorted(re.findall(r'\] Built ([A-Za-z0-9]+) \(',log))==sorted(names)
    else:
        assert re.findall(r'^lean -j4 -o (\w+)\.olean',log,re.M)==names
    found=re.findall(r"'(Spectrum\.[^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    c=Counter(a for a,_ in found)
    assert c==Counter(expected),(mode,Counter(expected)-c,c-Counter(expected))
    used={s for _,v in found for s in v.split(', ') if s}
    assert used<={'Classical.choice','propext','Quot.sound'}
    print(mode,len(found),'reports, no warnings, axioms:',sorted(used))
for f in [root/'README.md',root/'submission'/'Proof.md',root/'submission'/'Segments.md']:
    for link in re.findall(r'\]\((.*?)\)',f.read_text(encoding='utf8')):
        if not link.startswith('https:'):assert (f.parent/link).exists(),(f,link)
print('Local manuscript links verified.')
