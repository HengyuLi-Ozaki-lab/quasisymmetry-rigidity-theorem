import Limit74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Still75 (O : ValuationSubring K) (η : K) : Prop :=
  ∀ z ∈ intrinsic h, z ∈ O → Reduces O (η * δ z) 0

theorem scale75 (co : ConstantsIn O) (g : Tangent69 h O η)
    (all : Still75 h O η) (p : η * X h = 1)
    {b : ResidueField O} (hb : Reduces O (η / (k h)⁻¹^2) b) (nb : b ≠ 0) :
    Reduces O (δ η) (-2) := by
  rw [inv_pow,div_inv_eq_mul] at hb
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have a := all _ (mul_mem g.inside (pow_mem mk 2)) (as_member hb)
  have t : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [X,← mul_div_assoc,div_eq_iff nk,one_mul] at p
  have eq : η * δ (η * k h ^ 2) = (δ η + 2) * (η * k h ^ 2) := by
    rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul]
    simp only [Nat.cast_ofNat,show 2 - 1 = 1 from rfl,pow_one]
    linear_combination 2 * η * k h * p
  rw [eq] at a
  have q := (a.mul (hb.inv nb)).sub t
  rw [mul_assoc,mul_inv_cancel₀ (mul_ne_zero g.ne (pow_ne_zero 2 nk)),mul_one,
    add_sub_cancel_right,zero_mul,zero_sub] at q
  exact q

theorem rate75 (g : Tangent69 h O η) (all : Still75 h O η) (d : Reduces O (δ η) (-2))
    {z : K} (mz : z ∈ intrinsic h) (n : ℕ) {x : ResidueField O} (hz : Reduces O (η^n*z) x) :
    Reduces O (η^(n+1)*δ z) (2*n*x) := by
  have a := all _ (mul_mem (pow_mem g.inside n) mz) (as_member hz)
  have t : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have eq : η^(n+1)*δ z = η * δ (η^n*z) - (n:K)*δ η*(η^n*z) := by
    cases n with
    | zero => simp
    | succ i =>
      rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
        smul_eq_mul,show i.succ - 1 = i from rfl,pow_succ,pow_succ]
      ring
  rw [eq]
  convert a.sub ((t.mul d).mul hz) using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
