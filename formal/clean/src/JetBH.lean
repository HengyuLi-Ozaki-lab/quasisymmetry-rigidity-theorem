import PointBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


structure Triple where
  e : Form65
  l : Form65
  q : Form65

noncomputable def Triple.plus (a b : Triple) : Triple :=
  ⟨.add a.e b.e,.add a.l b.l,.add a.q b.q⟩

noncomputable def Triple.times (a b : Triple) : Triple :=
  ⟨.mul a.e b.e,.add (.mul a.l b.e) (.mul a.e b.l),
    .add (.mul a.e b.q) (.add (.mul a.l b.l) (.mul a.q b.e))⟩

noncomputable def width : Form65 := .mul (.lit 2) (.mul (.atom 2) (.atom 14))

/-- ω9, ω10, ω11, ω12, ω13 encode A,R,Y,Z,P respectively. -/
noncomputable def lane (j : ℕ) : Triple :=
  let A := Form65.atom 9
  let B := Form65.add (.lit 1) (.mul (.lit (-4)) A)
  let D := powHW1j width 2
  let C := powHW1j A 2
  if j=9 then ⟨.mul (.mul (.lit 2) (.atom 2)) (.mul width A),.lit 0,.lit 0⟩
  else if j=10 then ⟨width,.lit 0,.lit 0⟩
  else if j=11 then ⟨.mul D (.add (.lit (-1)) (.mul (.lit (-8)) A)),
    .mul D (.mul (.lit 32) (.mul width C)),.mul D (.mul D (.atom 11))⟩
  else if j=12 then ⟨.mul D (.mul (.lit 2) A),.mul D (.add (.mul (.lit (-4)) (.mul width C))
    (.mul (.lit (-20)) (.mul (.mul (.atom 2) (.atom 1)) (.mul A B)))),.mul D (.mul D (.atom 12))⟩
  else if j=13 then ⟨.mul (.lit (-1)) (.mul (.atom 0) B),
    .mul (.lit (-8)) (.mul (.atom 0) (.mul width A)),
    .mul (.lit (-2)) (.mul (.atom 0) (.mul D (.atom 13)))⟩
  else ⟨.atom j,.lit 0,.lit 0⟩

noncomputable def expand : Form65 → Triple :=
  @Form65.rec (fun _ => Triple) (fun n => ⟨.lit n,.lit 0,.lit 0⟩)
    lane (fun _ _ a b => a.plus b) (fun _ _ a b => a.times b)

noncomputable def degree : Form65 → ℕ :=
  @Form65.rec (fun _ => ℕ) (fun _ => 0) wt
    (fun _ _ x _ => x) (fun _ _ x y => x+y)

noncomputable def uniform : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun _ => true)
    (fun p q x y => x && y && decide (degree p=degree q))
    (fun _ _ x y => x && y)

noncomputable def Triple.val (a : Triple) (v : ℕ → K) :=
  a.e.eval v + v 10*a.l.eval v + v 10^2*a.q.eval v

noncomputable def inflate (v : ℕ → K) (j : ℕ) := v 10^wt j*(lane j).val v

noncomputable def Triple.top (a : Triple) : Form65 :=
  .add (expand a.e).q (.add (expand a.l).l (expand a.q).e)

noncomputable def Triple.pack (a : Triple) : Form65 := .add a.e (.add a.l a.q)

noncomputable def Triple.good (a : Triple) (d : ℕ) : Bool :=
  uniform a.e && uniform a.l && uniform a.q &&
  decide (degree a.e=d) && decide (degree a.l=d+1) && decide (degree a.q=d+2) &&
  exactBF (expand a.e).e && exactBF (.add (expand a.e).l (expand a.l).e)

structure Split where
  M : Form65
  N : Form65
  A : Form65
  P : Form65
  Z : Form65
  Y : Form65

noncomputable def vd : Form65 := .add (.mul (.lit 4) (.atom 9)) (.lit (-1))
noncomputable def pd : Form65 := .add (.mul (.lit 16) (.atom 13)) (.lit (-3))
noncomputable def zd : Form65 := .add (.mul (.atom 14) (.add (.mul (.lit 8) (.atom 12)) (.lit (-3))))
    (.mul (.lit 40) (.atom 1))
noncomputable def yd : Form65 := .add (.mul (.lit 4) (.atom 11)) (.lit 15)

noncomputable def Split.product (q : Split) : Form65 :=
  .add (.mul q.M q.N) (.mul vd (.add (.mul vd q.A)
    (.add (.mul pd q.P) (.add (.mul zd q.Z) (.mul yd q.Y)))))

noncomputable def test (p : Form65) (t : Triple) (s : Split) (d k : ℕ) : Bool :=
  check dblBB 9 0 (d+2) (subHW1j p t.pack) && t.good d &&
    exactBF (subHW1j (.mul (.lit k) t.top) s.product)

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
