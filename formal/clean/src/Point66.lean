import Assembly64

/-! At a normalized infinite point all third through sixth jet residues vanish.
All equations are those measured at the given valuation ring. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

theorem constants66 {F : Type} [Field F] [CharZero F] {q A J X Y Z W : F}
    (se : SecondRow 0 1 1 q 0 0 1 A)
    (ang : Angular61 0 1 1 q 0 0 J)
    (x : 8*X+normP5 1 1 1 0 A q 0 J 0=0)
    (y : 2*Y+normH5 1 1 1 0 A q 0 J 0=0)
    (z : 8*Z+normP6 1 1 1 0 A X q 0 J Y 0=0)
    (w : 2*W+normH6 1 1 1 0 A X q 0 J Y 0=0) :
    A=0 ∧ J=0 ∧ X=0 ∧ Y=0 ∧ Z=0 ∧ W=0 := by
  unfold SecondRow at se
  unfold Angular61 at ang
  have ea : A = 0 := by linear_combination se/8
  have ej : J = 0 := by linear_combination ang/2
  rw [ea,ej] at x y z w
  unfold normP5 at x
  unfold normH5 at y
  have ex : X = 0 := by linear_combination x/8
  have ey : Y = 0 := by linear_combination y/2
  rw [ex,ey] at z w
  unfold normP6 at z
  unfold normH6 at w
  refine ⟨ea,ej,ex,ey,?_,?_⟩
  · linear_combination z/8
  · linear_combination w/2

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

include p in
theorem measured_point66 (rows : FieldRows h r) (e : residue O c.e = 0) (u1 : c.U = 1) :
    (residue O c.V)^2 = -4 ∧ ∀ i : ℕ, 3 ≤ i → i ≤ 6 →
      Reduces O (seed58 h c i (k h)) 0 ∧ Reduces O (seed58 h c i (j h)) 0 := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  obtain ⟨_,_,_,_,i,a,b,g,_,se,ang,alt⟩ := measured_at63 h r p c d rows
  rcases alt with alt|⟨_,_,q2,tv,ei⟩
  · exact (zero_ne_one (e.symm.trans alt.1)).elim
  have ur : residue O c.U = 1 := by rw [u1,map_one]
  rw [ur,one_pow,mul_one] at q2
  obtain ⟨X,Y,hx,hy,x,y⟩ := step5_general h r p c rows g
  obtain ⟨Z,W,hz,hw,z,w⟩ := step6_general h r p c rows g hx hy
  rw [e,ur,tv,ei] at se ang x y z w
  obtain ⟨ea,ej,ex,ey,ez,ew⟩ := constants66 se ang x y z w
  have hk3 := g.k3
  have hj3 := g.j3
  have hk4 := g.k4
  have hj4 := g.j4
  rw [ei] at hk3
  rw [tv] at hj3
  rw [ea] at hk4
  rw [ej] at hj4
  rw [ex] at hx
  rw [ey] at hy
  rw [ez] at hz
  rw [ew] at hw
  refine ⟨q2,?_⟩
  intro n hlo hhi
  interval_cases n
  · exact ⟨hk3,hj3⟩
  · exact ⟨hk4,hj4⟩
  · exact ⟨hx,hy⟩
  · exact ⟨hz,hw⟩

end QSR.Integration.Ord.AxisField.Fast
