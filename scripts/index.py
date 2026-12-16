"""Bind the typeset article to the archived dependency trace and local sources."""
from pathlib import Path
from collections import deque
import re,json,hashlib
import sys
root=Path(__file__).resolve().parents[1]
paper=root/'paper'
comp=root/'companion'
here=comp/'lean'
rev=root/'formal'
logs=root/'records/clean-check'
docs=root/'docs'
docs.mkdir(exist_ok=True)
run=comp/'logs' if '--local' in sys.argv else root/'records/companion'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def require(test,description):
    if not test:raise ValueError(description)
g=json.loads((rev/'clean/graph.json').read_text())
require(len(g)==5084,'graph size')
for m,t in g.items():
    staged=rev/'clean/src'/(m.replace('.','/')+'.lean')
    require(t['sha256']==sha(staged),m)
print('PASS all 5084 formal sources match graph SHA-256',flush=True)
print('Target',sha(rev/'clean/src/QSR/Target.lean'),'Witness197',sha(rev/'clean/src/Witness197.lean'))
tagged={};pages={}
aux=(paper/'tmp/pdfs/main.aux').read_text()
for t in paper.glob('*.tex'):
    for j,line in enumerate(t.read_text().splitlines(),1):
        for tag in re.findall(r'\\lab\{([^}]+)\}',line):
            if tag=='#1':continue
            require(tag not in tagged,tag)
            tagged[tag]=f'../paper/{t.name}#L{j}'
for tag,number,page in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}',aux):
    pages[tag]=(number,page)
require(set(tagged)==set(pages),set(tagged)^set(pages))
print('PASS cross-reference labels',len(tagged))
names=[];modules=[];edges=[];lookup={}
for line in (logs/'edges.tsv').open():
    i,m,kind,name,dst=line.rstrip('\n').split('\t')
    require(int(i)==len(names),name)
    names.append(name);modules.append(m);lookup[name]=int(i)
    edges.append(list(map(int,dst.split())))
require(names[0]=='QSR.Integration.conjectureA','root')
todo=deque([0]);prev={0:None}
while todo:
    j=todo.popleft()
    for k in edges[j]:
        if k not in prev: prev[k]=j; todo.append(k)
require(len(prev)==len(edges)==158257 and sum(map(len,edges))==5424638,'trace counts')
require(sum(m in g for m in modules)==94441,'project count')
require(len({m for m in modules if m in g})==4879,'reachable modules')
print('PASS recorded trace 158257 reachable, 5424638 edges, 94441 from 4879 project modules')
catalog=re.findall(r'^(S\d+) (\S+) (\S+) direct refs (\d+)',(logs/'catalog.txt').read_text(),re.M)
milestones=re.findall(r'^#check @(\S+)',(rev/'Milestones.lean').read_text(),re.M)
require(len(catalog)==21 and len(milestones)==33,'catalog')
refs="""cor:necessary prop:closed cor:iff lem:rows red:pinney prop:seven sec:measured sec:field prop:dim sec:cover case:6 case:5 case:3 case:4 case:2 case:1 case:0 red:two prop:cert prop:stationary thm:QSR""".split()
role=['consequence','closed output','equivalence','row construction','ordinary point','period and field','measured data','field reduction','dimension and stronger identities','exhaustion','exclusion','exclusion','exclusion','exclusion','exclusion','exclusion','common pole','slow place','integer substitution','case 0 exclusion','existential core']
entries=[]
for j,(code,name,src,count) in enumerate(catalog):
    require(code==f'S{j+1:02}' and name==milestones[j] and g[modules[lookup[name]]]['source']==src and len(edges[lookup[name]])==int(count),code)
    entries.append((code,refs[j],name,role[j]))
for j,(name,ref) in enumerate(zip(milestones[21:],'sec:front sec:pinney red:pinney prop:dim sec:cover sec:cover sec:end eq:energies sec:labels red:two eq:integer eq:integer'.split(),strict=True)):
    entries.append((f'R{j+1:02}',ref,name,'support'))
for row in '''eq:formalcover QSR.Integration.Witness80
eq:formalcover QSR.Integration.CenterFailure80
eq:formalcover QSR.Integration.Ord.AxisField.Lower.Selected80
eq:formalcover QSR.Integration.Ord.AxisField.Lower.Mode80
eq:formalpos QSR.Integration.witness171
eq:formalzero QSR.Integration.witness194
eq:formalzero QSR.Integration.witness195
eq:formalzero QSR.Integration.Signs196
def:strong QSR.Target.Domain
def:strong QSR.Target.Equilibrium
def:strong QSR.Target.Flux
eq:strong QSR.Target.StrongQS
sec:conjecture QSR.Target.ConjectureA
eq:output QSR.Target.ClosedRotationOutput
prop:axis QSR.Target.strongQS_axis_rank
eq:intrinsic QSR.Target.strongQS_intrinsic_axis
lem:analytic QSR.InteriorMagneticTime.interior_magnetic_time
lem:mark QSR.Target.strongQS_axis_regular_periodic_flow_tube
eq:chart QSR.Target.strongQS_axis_magnetic_label_tube
lem:flat QSR.Target.strongQS_circle_axis_flat_rotation
lem:factor QSR.Target.tokamak_smooth_elimination_at
prop:tube QSR.Target.strongQS_smooth_circular_axis_tube
lem:point T1SmoothTube.strongQS_smooth_circular_axis_tube
sec:variable QSR.FrontResidual.pure_varying_strength_crossing
sec:first QSR.FrontCramer.finite_strength_crosses_level
eq:e2 QSR.Divergence.local_system_crossing
lem:signed QSR.DC.Rate.hit_section
eq:signed QSR.DC.Rate.signed_square
sec:two QSR.DC.Rate.offset_estimates
prop:closed QSR.Target.strongQS_closed_rotation_of_flux_profile
lem:rank QSR.Integration.Ord.AxisField.Lower.LastAF.nonzeroFull
lem:radial QSR.Integration.Ord.AxisField.Lower.centre_kernel87
lem:radial QSR.Integration.Ord.AxisField.Lower.rational87
prop:unit QSR.Integration.Ord.AxisField.Lower.no_nonnull164
prop:uorigin QSR.Integration.Ord.AxisField.Lower.OriginAS.ExactBH.Aligned.collapse
sec:select QSR.Integration.Ord.AxisField.Lower.Selected80
sec:labels QSR.Integration.Local196
app:rows QSR.Integration.Ord.AxisField.Lower.projection_identity
lem:velocity QSR.Integration.Ord.AxisField.Lower.no_velocity
lem:velocity QSR.Integration.Ord.AxisField.Lower.curvature_three
lem:log QSR.Integration.Ord.AxisField.Lower.finite_extension67
lem:log QSR.Integration.Ord.AxisField.Lower.physical_log67
eq:speeds QSR.Integration.Ord.AxisField.Lower.measured_pole67
prop:scale QSR.Integration.Ord.AxisField.Lower.measured_singular68
prop:scale QSR.Integration.Ord.AxisField.Lower.tangent69
prop:scale QSR.Integration.Ord.AxisField.Lower.measured_scale69
eq:top9 QSR.Integration.Ord.AxisField.Lower.vertical71
eq:top9 QSR.Integration.Ord.AxisField.Lower.measured_constraint71
eq:slowflow QSR.Integration.Ord.AxisField.Lower.no_slow74
eq:slowH QSR.Integration.Ord.AxisField.Lower.measured_quadratic74
eq:nullparts QSR.Integration.Ord.AxisField.Lower.measured_moving76
prop:scale QSR.Integration.Ord.AxisField.Lower.measured_growth77
eq:planeparts QSR.Integration.Ord.AxisField.Lower.swift78
lem:motions QSR.Integration.Ord.AxisField.Lower.noexp79
lem:motions QSR.Integration.Ord.AxisField.Lower.regular80
eq:opposites QSR.Integration.Pivot.normalized_independent
app:pinrows QSR.Integration.Ord.Lead.Perm.Body.FiveJet.separate
app:pinrows QSR.Integration.Ord.Lead.Perm.Body.FiveJet.extract
red:pinney QSR.Integration.Ord.Lead.Perm.Body.FiveJet.Sums.impossible
eq:equalhead QSR.Integration.Ord.AxisField.Lower.ConstAE.actual
eq:twovars QSR.Integration.Ord.AxisField.Lower.LastAF.necessary
lem:rank QSR.Integration.Ord.AxisField.Lower.LastAF.noEqual
eq:smallhead QSR.Integration.Ord.AxisField.Lower.SmallAC.noSlow
eq:smallhead QSR.Integration.Ord.AxisField.Lower.Bounded1.actualSlope
eq:match QSR.Integration.Ord.AxisField.Lower.Bounded1.actual
eq:readings QSR.Integration.Ord.AxisField.Lower.Bounded1.Next.Setup.outH
eq:readings QSR.Integration.Ord.AxisField.Lower.Bounded1.Next.Setup.outR
eq:readings QSR.Integration.Ord.AxisField.Lower.Bounded1.Next.Setup.outJ
eq:smalltest QSR.Integration.Ord.AxisField.Lower.Bounded1.Next.reject
eq:nullclock QSR.Integration.Ord.AxisField.Lower.narrowLite4o
lem:ratesep QSR.Integration.Ord.AxisField.Lower.physicalLite4o
eq:unitnull QSR.Integration.Ord.AxisField.Lower.enter2j
lem:unitnull QSR.Integration.Ord.AxisField.Lower.finite2w
case:2null QSR.Integration.witness_narrow2w
lem:realorbit QSR.Integration.Ord.AxisField.Lower.HarmonicGw.sign_relation
eq:quadraticpair QSR.Integration.Ord.AxisField.Lower.HarmonicGw.pair
lem:tworows QSR.Integration.Ord.AxisField.Lower.HarmonicGw.excludeOne
eq:profiles QSR.Integration.Ord.AxisField.Lower.CommonTP.read0
eq:profiles QSR.Integration.Ord.AxisField.Lower.CommonTP.read1
prop:stationary QSR.Integration.witness197'''.splitlines():
    ref,name=row.split()
    entries.append((f'D{len(entries)-32:02}',ref,name,'definition or related proof'))
local=[('prop:stationary','Assembly','stationary'),('sec:cover','Assembly','noSector'),('thm:QSR','Assembly','sameEquilibrium'),('eq:output','Assembly','rotation'),('eq:signed','Compression','signedEstimate'),('eq:energies','Compression','twoEnergies'),('lem:rank','RankFour','rankFour'),('lem:rank','RankFour','incompatible'),('case:3','Radial','radialFour'),('eq:homogeneous','Norm','homogeneousSubstitution'),('prop:cert','Norm','vanishingNorm'),('lem:lift','Norm','oneDegree'),('eq:top9','AxisTests','fastQuartic'),('prop:scale','AxisTests','regularTest'),('eq:planarB','AxisTests','planarIdentity'),('case:6','AxisTests','rotatingCoefficient'),('case:5','AxisTests','lineCompatibility'),('lem:radbound','Chart','quadraticBound'),('eq:direction','Chart','radialDirection'),('eq:rdiff','Chart','radialDerivative'),('eq:radmatrix','Chart','chartFour'),('lem:velocity','Chart','radialPole'),('eq:fibredefect','Chart','fibreDefect'),('eq:opposites','Oscillator','oppositeValues'),('eq:pinsource','Oscillator','fourthSource'),('eq:pinF','Oscillator','fourthPair'),('eq:pinuniv','Oscillator','shapeRange'),('eq:resmat','Unit','compatibility'),('eq:resmat','Unit','recoverTwo'),('eq:unitpoints','Unit','fixedPosition'),('eq:secondunit','Unit','twoRates')]
local += [('eq:smallranks','Two','smallRanks'),('eq:affinetest','Two','affineObservation'),('eq:physicalforce','Two','oppositeRoots'),('eq:smalltest','Two','scalarConflict'),('eq:bobs','Two','boundedObservation')]
local += [('lem:tworows','OrdinaryShort','gap'),('lem:tworows','OrdinaryShort','ordinary'),
          ('lem:tworows','SpecialShort','special'),('eq:nullcone','NullLaws','commonDirection'),
          ('lem:unitnull','NullLaws','threeCurves'),('eq:unitI','NullLaws','cancelCubic'),
          ('lem:udirections','NullLaws','unitDirections'),('eq:referencenull','NullLaws','edgeInvariant'),
          ('app:originlast','NullLaws','exteriorIndependent'),('eq:slowind','NullLaws','slowIndicial'),
          ('eq:slowbez','SlowCheck','cert_sound'),('eq:slowbez','SlowCheck','exclude')]
def source_line(path,name):
    token=name.split('.')[-1]
    for i,s in enumerate(path.read_text().splitlines(),1):
        if re.search(r'\b(theorem|lemma|def|structure|abbrev)\s+(?:[\w.]+\.)?'+re.escape(token)+r'(?=\s|\(|\{|:|$)',s):return i
    raise ValueError((name,path))
def loc(tag):
    number,page=pages[tag]
    return f'[{tag} · {number}]({tagged[tag]}) · [p. {page}](../paper/main.pdf#page={page})'
def bind(tag,code,name,path,label):
    if not path.startswith('../'):path='../companion/lean/'+path
    table.append((int(pages[tag][1]),tag,code,loc(tag),name,path,label))
table=[]; paths=[]
for code,tag,name,kind in entries:
    x=lookup[name];src=g[modules[x]]['source']
    src='formal/clean/src/'+modules[x].replace('.','/')+'.lean'
    line=source_line(root/src,name)
    bind(tag,code,name,'../'+src+'#L'+str(line),kind)
    hops=[]
    while x is not None:
        hops.append(names[x]);x=prev[x]
    paths.append('\t'.join([code,name,modules[lookup[name]],str(len(hops)-1),' -> '.join(reversed(hops))]))
for i,(tag,src,name) in enumerate(local):
    line=source_line(here/(src+'.lean'),name)
    ns='QSR.Paper.Shortcuts.' if src in ('OrdinaryShort','SpecialShort') else 'QSRPaper.Slow.' if src=='SlowCheck' else 'QSRPaper.'
    role={'Assembly':'local assembly','RankFour':'earlier coefficient argument','Radial':'alternate coordinates',
          'OrdinaryShort':'short proof for the ordinary root','SpecialShort':'short proof for the exceptional root',
          'SlowCheck':'soundness of the sparse identity check'}.get(src,'alternate coordinates' if name=='fastQuartic' else 'local algebra only')
    bind(tag,'N%02d'%(i+1),ns+name,src+'.lean#L'+str(line),role)
for i,ns in enumerate(['TwoThirds','SevenSixteenths']):
    path=here/'OtherRates.lean'
    start=path.read_text().splitlines().index('namespace QSRPaper.Rates.'+ns)
    line=next(j+1 for j,s in enumerate(path.read_text().splitlines()) if j>start and s.startswith('theorem noRoot '))
    bind('eq:marked','N%02d'%(len(local)+1+i),'QSRPaper.Rates.'+ns+'.noRoot','OtherRates.lean#L'+str(line),'primitive remainders and sign check')
require("PASS exact OtherRates.lean source from position rows "+sha(here/'OtherRates.lean') in (run/'orbit_cert.log').read_text(),'other ratios source')
bridge=(run/'bridge.log').read_text()
for path in [here/'bridge.py',here/'OrdinaryShort.lean',here/'SpecialShort.lean',rev/'clean/src/PairGw.lean',rev/'clean/src/FinalGw.lean']:
    require('sha256 '+path.name+' '+sha(path) in bridge,path)
bridge_name='QSR.Integration.Ord.AxisField.Lower.HarmonicGw.excludeOne'
require('PASS both new proofs compose at '+bridge_name in bridge and 'sorryAx' not in bridge,'bridge')
print('PASS both local shortcuts at the original excludeOne interface')
slow=(run/'slow_cert.log').read_text()
for path in [here/'slow_cert.py',here/'SlowCheck.lean',comp/'checks/slow_rank.py']:
    require('sha256 '+path.name+' '+sha(path) in slow,path)
for k in range(2):
    for path in [comp/f'tables/compact{k}.csv',comp/f'tmp/slow-lean/SlowLabel{k}.lean']:
        require('sha256 '+path.name+' '+sha(path) in slow,path)
    for j,result in enumerate(['closed','noRoot']):
        name=f'QSRPaper.Slow.Label{k}.{result}'
        require("'"+name+"' depends on axioms:" in slow and 'sorryAx' not in slow and f'PASS compact system {k} has no common root' in slow,name)
        line=source_line(here/'slow_cert.py',result)
        bind('eq:slowbez','G%d'%(2*k+j+1),name,'slow_cert.py#L'+str(line),'generated proof from the four compact rows')
print('PASS both generated identity checks and both characteristic-zero contradictions')
types=(here/'types.txt').read_text().strip().split('\n\n')
pub=(run/'published.log').read_text()
require(len(types)==21 and all(t.removeprefix('@').startswith(milestones[i]+' :') and t in pub for i,t in enumerate(types)),'printed types')
for f,k in [('Assembly','assembly'),('Published','published'),('Compression','compression'),('RankFour','rank'),('Radial','radial_lean'),('Norm','norm'),('AxisTests','axis_tests'),('Chart','chart'),('Oscillator','oscillator'),('Unit','unit_lean'),('Two','two'),('OrdinaryShort','ordinary_short'),('SpecialShort','special_short'),('NullLaws','null_laws'),('SlowCheck','slow_check'),('OtherRates','other_rates')]:
    log=(run/(k+'.log')).read_text()
    require('sha256 '+sha(here/(f+'.lean')) in log and 'PASS '+k.removesuffix('_lean')+' ' in log and 'sorryAx' not in log,k)
print('PASS 21 types in the recorded output and logs bound to sixteen Lean file digests')
(docs/'paths.tsv').write_text('key\tdeclaration\tmodule\tdistance\tpath in recorded trace\n'+'\n'.join(paths)+'\n')
out=['# Mathematical statements and formal sources','',
'The paper number and PDF page come from the compiled labels. S01–S21 are the original milestones. R denotes audited supporting results. D denotes definitions and related results, including alternative routes. N denotes the local Lean files. G links the two proofs per label to their source template. Regenerate them with python3 -B companion/lean/slow_cert.py --emit-only from the repository root. The [bridge log](../records/companion/bridge.log) checks the short proofs at the original interface. A reference to an exclusion identifies its full formal counterpart even where the manuscript still gives a partial argument. The statements may have different intermediate hypotheses or conclusions.','',
'The original formal dependency paths are in [paths.tsv](paths.tsv), with one shortest path from the root theorem per entry. The local assemblies and algebra are outside that graph. The page links require a PDF viewer that supports page fragments. The [full types](../companion/lean/types.txt) follow milestone order.','']
for title,sorter in [('Paper to Lean',lambda r:(r[0],r[1],r[2])),('Lean to paper',lambda r:r[4])]:
    out.extend(['## '+title,'','| Key | Paper | Lean declaration and source | Role |','|---|---|---|---|'])
    for _,_,code,location,name,path,kind in sorted(table,key=sorter):
        out.append(f'| {code} | {location} | [{name}]({path}) | {kind} |')
    out.append('')
(docs/'INDEX.md').write_text('\n'.join(out))
print('PASS bidirectional bindings',len(table),'original graph paths',len(paths),'local Lean results',len(local)+2,'generated',4)
