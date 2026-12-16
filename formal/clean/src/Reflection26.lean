import Reduction26

/-! The involution at infinity is the rescaling of the genuine derivative
of the other logarithmic velocity N/z. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open IsLocalRing
set_option maxHeartbeats 1100000
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j) {V : ValuationSubring F}

theorem reflected_m : d (f.N / f.z) / (f.N / f.z) = f.s / f.N - f.m := by
  have h := congrArg d (div_mul_cancel₀ f.N f.z_ne)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
  unfold s m
  field_simp [f.z_ne,f.N_ne] at h ⊢
  linear_combination f.N * h

theorem reflected_ell : d (f.s / f.N - f.m) =
    d f.s / f.N - (f.s / f.N)^2 - f.ell := by
  have h := congrArg d (div_mul_cancel₀ f.s f.N_ne)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,show d f.N = f.s from rfl] at h
  rw [map_sub,ell]
  field_simp [f.N_ne] at h ⊢
  linear_combination f.N * h

def inverseN (EV : ∀ x ∈ layer d k j 1, x ∈ V) : V :=
  restrictBase EV ⟨f.N⁻¹,inv_mem f.Nz_mem.1⟩

theorem scaled_reflection (EV : ∀ x ∈ layer d k j 1, x ∈ V)
    (c : Scale V f.s f.m) {w l : V} (lw : (l : F) = (c.e : F)^2 * f.ell)
    (ww : (w : F) = (c.e : F)^2 * d f.s) :
    ((c.s * f.inverseN EV - c.m : V) : F) =
      (c.e : F) * (d (f.N / f.z) / (f.N / f.z)) ∧
    ((w * f.inverseN EV - (c.s * f.inverseN EV)^2 - l : V) : F) =
      (c.e : F)^2 * d (d (f.N / f.z) / (f.N / f.z)) := by
  rw [f.reflected_m,f.reflected_ell]
  change (c.s : F)*f.N⁻¹ - c.m = _ ∧
    (w : F)*f.N⁻¹ - ((c.s : F)*f.N⁻¹)^2 - (l : F) = _
  rw [ww,lw,c.first,c.second]
  constructor <;> simp only [div_eq_mul_inv] <;> ring

end QSR.Integration.Ord.AxisField.Fiber
