import Form91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

section
variable {F : Type} [Field F] (v : Term55 → F)
variable (ad : ∀ a b, v (.add a b) = v a + v b) (mu : ∀ a b, v (.mul a b) = v a * v b)
variable (po : ∀ a n, v (.pow a n) = v a ^ n) (ne : ∀ a, v (.neg a) = -v a) (lit : ∀ n, v (.lit n) = (n:F))
include ad mu po ne lit

theorem abstract91P0 : v face91P0 = form91P0 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (vy89 1)) (v (vy89 2)) 1 (v (.atom 2)) (v W74) (v ySlot91) := by
  simp only [face91P0,form91P0,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract91P1 : v face91P1 = form91P1 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) 1 (v (.atom 2)) (v W74) (v ySlot91) := by
  simp only [face91P1,form91P1,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract91P2 : v face91P2 = form91P2 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) 1 (v (.atom 2)) (v W74) (v ySlot91) := by
  simp only [face91P2,form91P2,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract91P3 : v face91P3 = form91P3 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) 1 (v (.atom 2)) (v W74) (v ySlot91) := by
  simp only [face91P3,form91P3,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem abstract91P4 : v face91P4 = form91P4 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (hx89 6)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) (v (vy89 6)) 1 (v (.atom 2)) (v W74) (v ySlot91) := by
  simp only [face91P4,form91P4,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

end
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem read91P0 : read55 h r face91P0 = form91P0 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) :=
  abstract91P0 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read91P1 : read55 h r face91P1 = form91P1 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) :=
  abstract91P1 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read91P2 : read55 h r face91P2 = form91P2 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) :=
  abstract91P2 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read91P3 : read55 h r face91P3 = form91P3 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) :=
  abstract91P3 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read91P4 : read55 h r face91P4 = form91P4 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (hx89 6)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) (read55 h r (vy89 6)) 1 (read55 h r (.atom 2)) (read55 h r W74) (read55 h r ySlot91) :=
  abstract91P4 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

end QSR.Integration.Ord.AxisField.Lower
