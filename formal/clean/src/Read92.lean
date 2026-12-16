import Form92
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000

section
variable {F : Type} [Field F] (v : Term55 → F)
variable (ad : ∀ a b, v (.add a b) = v a + v b) (mu : ∀ a b, v (.mul a b) = v a * v b)
variable (po : ∀ a n, v (.pow a n) = v a ^ n) (ne : ∀ a, v (.neg a) = -v a) (lit : ∀ n, v (.lit n) = (n:F))
include ad mu po ne lit

theorem abstract92H0 : v face92H0 = form92H0 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) 1 (v (.atom 2)) (v W74) (v ySlot91) (v zSlot92) (v rSlot92) := by
  simp only [face92H0,form92H0,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract92H1 : v face92H1 = form92H1 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) 1 (v (.atom 2)) (v W74) (v ySlot91) (v zSlot92) (v rSlot92) := by
  simp only [face92H1,form92H1,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract92H2 : v face92H2 = form92H2 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) 1 (v (.atom 2)) (v W74) (v ySlot91) (v zSlot92) (v rSlot92) := by
  simp only [face92H2,form92H2,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract92H3 : v face92H3 = form92H3 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (hx89 6)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) (v (vy89 6)) 1 (v (.atom 2)) (v W74) (v ySlot91) (v zSlot92) (v rSlot92) := by
  simp only [face92H3,form92H3,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

end
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read92H0 : read55 h r face92H0 = form92H0 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) (read55 h r zSlot92) (read55 h r rSlot92) :=
  abstract92H0 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read92H1 : read55 h r face92H1 = form92H1 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) (read55 h r zSlot92) (read55 h r rSlot92) :=
  abstract92H1 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read92H2 : read55 h r face92H2 = form92H2 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) (read55 h r zSlot92) (read55 h r rSlot92) :=
  abstract92H2 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read92H3 : read55 h r face92H3 = form92H3 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (hx89 6)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) (read55 h r (vy89 6)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) (read55 h r zSlot92) (read55 h r rSlot92) :=
  abstract92H3 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

end QSR.Integration.Ord.AxisField.Lower
