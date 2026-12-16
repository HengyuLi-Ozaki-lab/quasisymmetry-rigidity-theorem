from pathlib import Path
import sys, json
s=Path("Inputs2iK.lean").read_text().split("noncomputable def u0 ")[0]
s=s.replace("namespace QSR.Integration.RankI","namespace QSR.Integration.RankI.Compact")
s+="""
noncomputable def decode : ℕ → ℕ → List ℤ :=
  @Nat.rec (fun _ => ℕ → List ℤ) (fun _ => [])
    (fun _ fn n => (Int.ofNat (n%2^320) - (2:ℤ)^319) :: fn (n/2^320))
"""
def code(cs):
    assert all(abs(c) < 2**319 for c in cs)
    n=sum((v+2**319)<<(320*j) for j,v in enumerate(cs))
    return f'decode {len(cs)} {hex(n)}'
data=json.loads(Path('../W2i/Direct2i.json').read_text())
for i,x in enumerate(data['multipliers']):
 s+=f'\nnoncomputable def u{i} : List (ℕ × ℕ × ℕ × List ℤ) :=\n ['
 s+=',\n  '.join(f'({i},{j},{k},{code(cs)})' for i,j,k,cs in sorted(x))+']\n'
s+='\nnoncomputable def den : List ℤ := '+code(data['D'])+'\n\nend QSR.Integration.RankI.Compact\n'
if '--check' in sys.argv:assert s==Path("Chunks2iK.lean").read_text()
else:Path("Chunks2iK.lean").write_text(s)
print('Chunks2iK',len(s))

