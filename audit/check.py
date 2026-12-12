"""Check coverage, standardized axiom reports, the v7 signatures and optional replays."""
from pathlib import Path as P
import re, sys, csv, collections, json, hashlib

def require(ok, reason):
    if not ok:
        raise SystemExit(reason)

out = P(sys.argv[1])
names = list(csv.DictReader(open('audit/names.tsv'),delimiter='\t'))
index = {n['declaration']: n for n in names}
require(len(names)==len(index)==686, 'Unexpected number of declarations')
source = sorted([*P('QuantifierPolymorphism').glob('*.lean'), *P('Paper').glob('*.lean')])
require(len(source)==61,'Unexpected module count')
found = {}
for p in source:
    txt = p.read_text()
    require(not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|implemented_by|extern)\b',txt),f'Inspect {p}')
    for i,s in enumerate(txt.splitlines(),1):
        m = re.match(r'^(?:@\[.*?\] )?(?:theorem|lemma) ([^ (]+)',s)
        if m:
            found[str(p),i]=m[1]
for row in names:
    n=found.pop((row['file'],int(row['line'])), None)
    require(n and row['declaration'].endswith('.'+n),'Missing declaration '+row['declaration'])
require(not found, 'Extra theorems '+repr(found))
for f in [P('Paper.lean'),P('QuantifierPolymorphism.lean')]:
    require(all(not line.strip() or line.startswith(('import ','--','#print axioms ')) for line in f.read_text().splitlines()), 'Unexpected wrapper code')
print('Source index covers 686 named theorems in 61 modules.')
allowed={'propext','Quot.sound','Classical.choice'}
extra=['DescriptiveComplexity.setSplitting_NP_complete','DescriptiveComplexity.mem_NP_iff_le_ntmAccept','DescriptiveComplexity.mem_PTIME_iff_le_dtmAccept']
def check_axioms(path, expected):
    records={}
    for line in path.read_text().splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        require(m,'Unexpected output '+line)
        name=m[1]
        require(name not in records,'Duplicate '+name)
        axs=set((m[2] or '').split(', '))-{''}
        require(axs.issubset(allowed), 'Nonstandard axiom for '+name+' '+str(axs-allowed))
        records[name]=tuple(sorted(axs))
    require(set(expected)==records.keys(),'Unexpected audit list in '+str(path))
    return records
rs = check_axioms(out/'Axioms.txt',list(index)+extra)
require(rs==check_axioms(P('Axioms.txt'),list(index)+extra),'Changed axiom dependencies')
solo=check_axioms(out/'Standalone.log',[n for n in index if n.startswith('QP.')])
require(all(rs[n]==v for n,v in solo.items()), 'Standalone audit changed')
print('Only standard axioms in 686 project theorems and three dependency checks.')
print('Axiom classes for project declarations only',collections.Counter(rs[n] for n in index))
print('Standalone axiom reports agree for',len(solo),'theorems.')
old = P('audit/v7.types').read_text()
new = (out/'Signatures.tsv').read_text()
require(len(new.splitlines())==205,'Signature check did not cover all 204 theorems and helper')
require(old.replace('QP.unroll._proof_3{}','QP.unroll._proof_1{}').replace('QP.unroll._proof_3\t','QP.unroll._proof_1\t')==new,'Check the change in normalized signatures')
print('204 legacy types agree after accounting for one renamed bound proof. The bound proof type also agrees.')
for f in ['Build.log','Statements.log','Examples.log','Contract.log']:
    s=(out/f).read_text()
    require(not re.search(r'(error:|warning:|declaration uses .sorry.|sorryAx)',s,re.I),'Inspect '+f)
require('All finite checks passed.' in (out/'Checks.log').read_text(), 'Finite checks missing')
for file in ['SerialOfficial.log','SerialSecond.log']:
    if (out/file).exists():
        log=(out/file).read_text()
        passed=re.findall(r'^PASS (\S+)$',log,re.M)
        require(set(passed)=={'.'.join(p.with_suffix('').parts) for p in source}|{'Standalone'},'Incomplete replay '+file)
        if file=='SerialSecond.log':
            replayed=set(re.findall(r'^adding thmDecl (.+)$',log.split('BEGIN Standalone')[0],re.M))
            require(set(index).issubset(replayed),'Second checker missed '+str(set(index)-replayed))
        print(file, 'all proof modules and Standalone passed.')
if (out/'Closure.log').exists():
    s=(out/'Closure.log').read_text()
    require(re.findall(r'^VERIFIED (\S+)$',s,re.M)==list(index)+extra and 'Constructors and recursors match.' in s,'Missing independent replay')
    print('Lean4Lean replayed all 689 roots from an empty environment.')
require('Exit 0' in (out/'Fresh.log').read_text(),'Missing fresh replay') if (out/'Fresh.log').exists() else None
print('All requested regression checks passed.')
