import Poly89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

set_option maxHeartbeats 220000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem eval_add89 (v w : Term55) : read55 h r (.add v w) = read55 h r v + read55 h r w := rfl
theorem eval_mul89 (v w : Term55) : read55 h r (.mul v w) = read55 h r v * read55 h r w := rfl
theorem eval_pow89 (v : Term55) (n : ℕ) : read55 h r (.pow v n) = read55 h r v ^ n := rfl
theorem eval_neg89 (v : Term55) : read55 h r (.neg v) = -read55 h r v := rfl
theorem eval_lit89 (n : ℕ) : read55 h r (.lit n) = (n:K) := rfl


section
variable {F : Type} [Field F] (v : Term55 → F)
variable (ad : ∀ a b, v (.add a b) = v a + v b) (mu : ∀ a b, v (.mul a b) = v a * v b)
variable (po : ∀ a n, v (.pow a n) = v a ^ n) (ne : ∀ a, v (.neg a) = -v a) (lit : ∀ n, v (.lit n) = (n:F))
include ad mu po ne lit

theorem polynomial89P0 : v face89P0 = raw89P0 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (vy89 1)) := by
  simp only [face89P0,raw89P0,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89P1 : v face89P1 = raw89P1 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (vy89 1)) (v (vy89 2)) := by
  simp only [face89P1,raw89P1,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89P2 : v face89P2 = raw89P2 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) := by
  simp only [face89P2,raw89P2,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89P3 : v face89P3 = raw89P3 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) := by
  simp only [face89P3,raw89P3,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89P4 : v face89P4 = raw89P4 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (hx89 6)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) := by
  simp only [face89P4,raw89P4,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89H0 : v face89H0 = raw89H0 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) := by
  simp only [face89H0,raw89H0,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89H1 : v face89H1 = raw89H1 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) := by
  simp only [face89H1,raw89H1,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89H2 : v face89H2 = raw89H2 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) := by
  simp only [face89H2,raw89H2,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89H3 : v face89H3 = raw89H3 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) (v (vy89 6)) := by
  simp only [face89H3,raw89H3,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89G0 : v face89G0 = raw89G0 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) := by
  simp only [face89G0,raw89G0,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89G1 : v face89G1 = raw89G1 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) := by
  simp only [face89G1,raw89G1,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89G2 : v face89G2 = raw89G2 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) := by
  simp only [face89G2,raw89G2,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

theorem polynomial89G3 : v face89G3 = raw89G3 (v (hx89 0)) (v (hx89 1)) (v (hx89 2)) (v (hx89 3)) (v (hx89 4)) (v (hx89 5)) (v (hx89 6)) (v (vy89 1)) (v (vy89 2)) (v (vy89 3)) (v (vy89 4)) (v (vy89 5)) (v (vy89 6)) := by
  simp only [face89G3,raw89G3,ad,mu,po,ne,lit,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

end

theorem read89P0 : read55 h r face89P0 = raw89P0 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (vy89 1)) :=
  polynomial89P0 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89P1 : read55 h r face89P1 = raw89P1 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) :=
  polynomial89P1 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89P2 : read55 h r face89P2 = raw89P2 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) :=
  polynomial89P2 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89P3 : read55 h r face89P3 = raw89P3 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) :=
  polynomial89P3 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89P4 : read55 h r face89P4 = raw89P4 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (hx89 6)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) :=
  polynomial89P4 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89H0 : read55 h r face89H0 = raw89H0 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) :=
  polynomial89H0 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89H1 : read55 h r face89H1 = raw89H1 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) :=
  polynomial89H1 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89H2 : read55 h r face89H2 = raw89H2 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) :=
  polynomial89H2 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89H3 : read55 h r face89H3 = raw89H3 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) (read55 h r (vy89 6)) :=
  polynomial89H3 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89G0 : read55 h r face89G0 = raw89G0 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) :=
  polynomial89G0 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89G1 : read55 h r face89G1 = raw89G1 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) :=
  polynomial89G1 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89G2 : read55 h r face89G2 = raw89G2 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) :=
  polynomial89G2 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

theorem read89G3 : read55 h r face89G3 = raw89G3 (read55 h r (hx89 0)) (read55 h r (hx89 1)) (read55 h r (hx89 2)) (read55 h r (hx89 3)) (read55 h r (hx89 4)) (read55 h r (hx89 5)) (read55 h r (hx89 6)) (read55 h r (vy89 1)) (read55 h r (vy89 2)) (read55 h r (vy89 3)) (read55 h r (vy89 4)) (read55 h r (vy89 5)) (read55 h r (vy89 6)) :=
  polynomial89G3 (read55 h r) (eval_add89 h r) (eval_mul89 h r) (eval_pow89 h r) (eval_neg89 h r) (eval_lit89 h r)

end QSR.Integration.Ord.AxisField.Lower
