import Assembly63
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

theorem constants64 {F : Type} [Field F] [CharZero F] {q A J X Y Z W U L : F}
    (hq : q^2=8)
    (se : SecondRow 1 1 1 q (-1) (-6*q) 1 A)
    (ang : Angular61 1 1 1 q (-1) (-6*q) J)
    (x : 8*X+normP5 1 1 1 (-1) A q (-6*q) J 1=0)
    (y : 2*Y+normH5 1 1 1 (-1) A q (-6*q) J 1=0)
    (z : 8*Z+normP6 1 1 1 (-1) A X q (-6*q) J Y 1=0)
    (w : 2*W+normH6 1 1 1 (-1) A X q (-6*q) J Y 1=0)
    (u : 8*U+normP7 1 1 1 (-1) A X Z q (-6*q) J Y W 1=0)
    (l : 2*L+normH7 1 1 1 (-1) A X Z q (-6*q) J Y W 1=0) :
    A=5 ∧ J=26*q ∧ X= -11 ∧ Y= -60*q ∧ Z= -11 ∧ W= -476*q ∧ U=491 ∧ L=9576*q := by
  unfold SecondRow at se
  unfold Angular61 at ang
  have q3 : q^3 = 8*q := by rw [pow_succ,hq]
  have q4 : q^4 = 64 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hq]; norm_num
  have ea : A = 5 := by ring_nf at se; rw [hq] at se; linear_combination se/8
  have ej : J = 26*q := by linear_combination ang/2
  rw [ea,ej] at x y z w u l
  unfold normP5 at x
  unfold normH5 at y
  ring_nf at x y
  simp only [hq,q3,q4] at x y
  have ex : X = -11 := by linear_combination x/8
  have ey : Y = -60*q := by linear_combination y/2
  rw [ex,ey] at z w u l
  unfold normP6 at z
  unfold normH6 at w
  ring_nf at z w
  simp only [hq,q3,q4] at z w
  have ez : Z = -11 := by linear_combination z/8
  have ew : W = -476*q := by linear_combination w/2
  rw [ez,ew] at u l
  unfold normP7 at u
  unfold normH7 at l
  ring_nf at u l
  simp only [hq,q3,q4] at u l
  refine ⟨ea,ej,ex,ey,ez,ew,?_,?_⟩
  · linear_combination u/8
  · linear_combination l/2

end QSR.Integration.Ord.AxisField.Fast
