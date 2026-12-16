import Rows58
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable (f : Fiber δ (k h) (j h))

def LastFailure : Prop :=
  ∃ (O : ValuationSubring K) (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h))
    (i t a b X Y Z W : ResidueField O),
    let J := seed58 h c
    let μ := putConstant p.base
    let z := residue O c.e
    let v := residue O c.V
    let x := μ ((m.b:ℂ)/m.a)
    let y := μ ((m.lam:ℂ)/m.a)
    residue O c.U = 0 ∧ (z=1 ∨ z=0 ∧ v=1) ∧
    Reduces O (J 3 (k h)) i ∧ Reduces O (J 3 (j h)) t ∧
    Reduces O (J 4 (k h)) a ∧ Reduces O (J 4 (j h)) b ∧
    Reduces O (J 5 (k h)) X ∧ Reduces O (J 5 (j h)) Y ∧
    Reduces O (J 6 (k h)) Z ∧ Reduces O (J 6 (j h)) W ∧
    8*i+2*1*v^2+40*1*z^2=0 ∧
    -72*i*z+8*a+6*t*v+20*1*v^2*z-160*1*z^3=0 ∧
    -2*i*v+2*b+14*t*z+12*1*v*z^2=0 ∧
    rowG57 z 1 v t x y i a b = 0 ∧
    ThreeRates z 1 v t i a b X Y Z ∧
    2*W+normH6 1 1 0 i a X v t b Y z=0 ∧
    ¬ EndRows z 1 v t x y i a b X Y Z

theorem last_failure (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) : LastFailure h f := by
  obtain ⟨O,q,c,d,i,z,hi,first,bad⟩ := high_obstruction h r f rows mf high
  obtain ⟨a,b,ha,hb,p1,p2⟩ := measured_pair h r f rows mf q c d hi
  have g := measured_four h r c f rows mf q d hi ha hb
  have eq := measured_g h r f q c d rows mf hi ha hb
  have w := (finite_center_data h r f c d rows mf q).1
  rw [w,map_one] at first p1 p2 eq
  let p : FirstCenter h O := ⟨q.base,q.nonzero,q.curv,q.shear,q.small,q.rate⟩
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,rates,last⟩ := measured_rates h r p c rows g
  refine ⟨O,q,c,i,residue O d.T,a,b,X,Y,Z,W,z,c.alternatives z,
    g.k3,g.j3,g.k4,g.j4,hx,hy,hz,hw,first,p1,p2,eq,rates,last,?_⟩
  intro final
  apply bad
  unfold EightAt
  simp only [w,map_one,show ((1:O):K) = (1:K) from rfl,jet_one]
  exact ⟨a,b,X,Y,Z,g.k4,g.j4,hx,hy,hz,p1,p2,last_rows rates eq final⟩

end QSR.Integration.Ord.AxisField.Fast
