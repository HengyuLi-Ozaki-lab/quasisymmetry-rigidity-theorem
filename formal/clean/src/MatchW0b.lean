import FaceW0b
import SlotsW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {t : K} {k₀ b x y z : ResidueField O}

theorem match0b (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (rk : Reduces O (k h) k₀) (nk : k₀ ≠ 0) (dk : δ (k h)=0)
    (st : Reduces O t 0) (se : Reduces O (j h)⁻¹ 0) (nj : j h ≠ 0)
    (jets : ∀ n, t^n*δ^[n] (j h)/j h ∈ O)
    (rb : Reduces O (t*j h) b)
    (rx : Reduces O (t*δ (j h)/j h) x)
    (ry : Reduces O (t^2*δ^[2] (j h)/j h) y)
    (rz : Reduces O (t^3*δ^[3] (j h)/j h) z) :
    polP0b (putConstant co (m.a:ℂ)*b) x y z = 0 ∧
    polH0b (putConstant co (m.a:ℂ)*b) x y z = 0 := by
  let a := realInclusion m.a
  have slots := slots0b h r co rk dk jets
  have low := low0b h r co rk nk st se nj (as_member rb) slots
  have rv : Reduces O (a*(t*j h)) _ := (co.specialize (m.a:ℂ)).mul rb
  constructor
  · have p := low 4 2 remP0b certP0b
    change Reduces O (t^4*(j h)⁻¹^2*(read55 h r (.mul (.lit 2) (.atom 2)) *
      read55 h r originalP59 - k h^4 * rawP0b a (j h) (δ (j h)) (δ^[2] (j h)) (δ^[3] (j h)))) 0 at p
    have vanish : read55 h r originalP59=0 := rowP_zero h r rows
    rw [vanish,mul_zero,zero_sub,mul_neg,mul_left_comm,scaleP0b _ _ _ _ _ _ nj] at p
    have q := (((rk.pow 4).mul (redP0b rv rx ry rz)).neg.unique p)
    exact (mul_eq_zero.mp (neg_eq_zero.mp q)).resolve_left (pow_ne_zero _ nk)
  · have p := low 5 3 remH0b certH0b
    change Reduces O (t^5*(j h)⁻¹^3*(read55 h r (.lit 12) *
      read55 h r originalH59 + k h^6 * rawH0b a (j h) (δ (j h)) (δ^[2] (j h)) (δ^[3] (j h)))) 0 at p
    have vanish : read55 h r originalH59=0 := hstar_read h r rows
    rw [vanish,mul_zero,zero_add,mul_left_comm,scaleH0b _ _ _ _ _ _ nj] at p
    have q := ((rk.pow 6).mul (redH0b rv rx ry rz)).unique p
    exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ nk)

theorem match_zero0b {F : Type} [Field F] [CharZero F] {l : F}
    (rate : ∃ n m : ℕ, n ≠ 0 ∧ (n:F)*l = -m)
    (p : polP0b 0 1 (1-l) ((1-2*l)*(1-l)) = 0) : False := by
  obtain ⟨n,m,nn,r⟩ := rate
  have a : 1-l ≠ 0 := by
    intro z
    apply (show ((n+m:ℕ):F) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
    rw [Nat.cast_add]
    linear_combination (n:F)*z + r
  have b : 2-3*l ≠ 0 := by
    intro z
    apply (show ((2*n+3*m:ℕ):F) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
    push_cast
    linear_combination (n:F)*z + 3*r
  apply mul_ne_zero (mul_ne_zero (by norm_num : (4:F) ≠ 0) a) b
  unfold polP0b at p
  push_cast at p
  linear_combination p

theorem match_unit0b {F : Type} [Field F] [CharZero F] {b : F}
    (p : polP0b b 1 2 6 = 0) (q : polH0b b 1 2 6 = 0) : b = -1 := by
  unfold polP0b at p
  unfold polH0b at q
  push_cast at p q
  by_contra h
  have nn : (b+1)^2 ≠ 0 := pow_ne_zero 2 (fun e => h (eq_neg_of_add_eq_zero_left e))
  have a : b^2+23*b+40=0 := by
    apply (mul_eq_zero.mp (show (b+1)^2*(b^2+23*b+40)=0 from by linear_combination p)).resolve_left nn
  have g : 11*b^3+352*b^2+671*b+240=0 := by
    apply (mul_eq_zero.mp (show (b+1)^2*(11*b^3+352*b^2+671*b+240)=0 from by linear_combination q)).resolve_left nn
  have u : b= -20/11 := by linear_combination ((11*b+99)*a-g) / 2046
  rw [u] at a
  norm_num at a

end QSR.Integration.Ord.AxisField.Lower
