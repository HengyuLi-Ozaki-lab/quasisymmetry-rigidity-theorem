import PeriodOrder50

/-! Opposite time places, and the polynomial obstruction at infinity.
No compatibility of a valuation ring with conjugation is assumed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open IsLocalRing Polynomial
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1700000
variable {O : ValuationSubring K} {z y : K} {c : ℂ}

theorem conjugate_small (small : Reduces O y 0) :
    Reduces (O.comap conjugateK) (conjugateK y) 0 := by
  by_cases ny : y = 0
  · rw [ny,map_zero]
    exact Reduces.zero _
  have out : (conjugateK y)⁻¹ ∉ O.comap conjugateK := by
    rw [ValuationSubring.mem_comap,map_inv₀,conjugateK_twice]
    intro hi
    have r := small.mul (Reduces.self (O:=O) ⟨_,hi⟩)
    change Reduces O (y*y⁻¹) _ at r
    rw [mul_inv_cancel₀ ny,zero_mul] at r
    exact one_ne_zero ((Reduces.one O).unique r)
  obtain ⟨a,eq,_,zero⟩ := pole_inverse out
  have h := eq_inv_of_mul_eq_one_left eq
  rw [inv_inv] at h
  exact ⟨a,h,zero⟩

namespace ClockPlace
variable (g : ClockPlace O z c)
include g

theorem opposite (sym : conjugateK z = z⁻¹) :
    ClockPlace (O.comap conjugateK) z⁻¹ (-c) := by
  have tiny := conjugate_small g.small
  rw [sym] at tiny
  refine ⟨?_,tiny,inv_ne_zero g.nz,?_⟩
  · intro v
    rw [ValuationSubring.mem_comap,conjugateK_constant]
    exact g.base _
  · rw [Derivation.leibniz_inv,smul_eq_mul,g.rate,map_neg]
    have nz := g.nz
    field_simp [nz]
    ring

theorem anti_reduces (sym : conjugateK z = z⁻¹) (real : conjugateK y = y)
    {b : ℂ} (r : Reduces O y (putConstant g.base b)) :
    Reduces (O.comap conjugateK) y (putConstant (g.opposite sym).base (starRingEnd ℂ b)) := by
  have sub := r.sub (g.base.specialize b)
  rw [sub_self] at sub
  have t := conjugate_small sub
  rw [map_sub,real,conjugateK_constant] at t
  simpa only [sub_add_cancel,zero_add] using t.add ((g.opposite sym).base.specialize (starRingEnd ℂ b))

theorem polynomial_inverse (p : ℂ[X]) (inside : aeval (z⁻¹) p ∈ O) :
    p.natDegree = 0 := by
  by_contra ne
  letI : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero g.nz)
  have h := eval₂_reverse_mul_pow (algebraMap ℂ K) (z⁻¹) p
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv] at h
  have eq : aeval z p.reverse = aeval (z⁻¹) p * z ^ p.natDegree := by
    rw [aeval_def,aeval_def]
    exact (div_eq_iff (pow_ne_zero _ g.nz)).mp h
  have p0 := g.polynomial p.reverse
  rw [eq,← coeff_zero_eq_eval_zero,coeff_zero_reverse] at p0
  have a := (Reduces.self (O:=O) ⟨_,inside⟩).mul (g.small.pow p.natDegree)
  rw [zero_pow ne,mul_zero] at a
  have bad := p0.unique a
  have nil := leadingCoeff_eq_zero.mp ((map_eq_zero_iff _ (putConstant g.base).injective).mp bad)
  exact ne (by rw [nil,natDegree_zero])

theorem laurent_constant (sym : conjugateK z = z⁻¹) (real : conjugateK y = y)
    (inside : y ∈ O) (p q : ℂ[X]) (sum : y = aeval z p + aeval (z⁻¹) q) :
    ∃ v : ℂ, y = algebraMap ℂ K v := by
  obtain ⟨a,ea,_⟩ := g.polynomial p
  have iq : aeval (z⁻¹) q ∈ O := by
    rw [← add_sub_cancel_left (aeval z p) (aeval (z⁻¹) q),← sum]
    exact O.sub_mem inside (ea ▸ a.property)
  have qt := eq_C_of_natDegree_eq_zero (g.polynomial_inverse q iq)
  rw [qt,aeval_C] at sum
  have iy : y ∈ O.comap conjugateK := by rw [ValuationSubring.mem_comap,real];exact inside
  have pt := eq_C_of_natDegree_eq_zero ((g.opposite sym).polynomial_inverse p (by
    rw [inv_inv,← add_sub_cancel_right (aeval z p) (algebraMap ℂ K (q.coeff 0)),← sum]
    exact (O.comap conjugateK).sub_mem iy ((g.opposite sym).base _)))
  refine ⟨p.coeff 0 + q.coeff 0,?_⟩
  rw [sum,pt,aeval_C,map_add,coeff_C_zero]

end ClockPlace
end QSR.Integration.Ord.AxisField.Time
