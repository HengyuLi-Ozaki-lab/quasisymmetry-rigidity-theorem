import Assembly49

/-! An analytic arclength clock with D z = c z. A rational function
in z is a quotient of powers times a unit. We compute derivatives in
the original field before taking residues. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet IsLocalRing Polynomial
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1300000

structure ClockPlace (O : ValuationSubring K) (z : K) (c : ℂ) : Prop where
  base : ConstantsIn O
  small : Reduces O z 0
  nz : z ≠ 0
  rate : δ z = algebraMap ℂ K c * z

variable {O : ValuationSubring K} {z y : K} {c : ℂ}

theorem clock_place (tr : Transcendental ℂ z) (rate : δ z = algebraMap ℂ K c * z) :
    ∃ O : ValuationSubring K, ClockPlace O z c := by
  have nz : z ≠ 0 := by rintro rfl; exact tr isAlgebraic_zero
  have ti : Transcendental ℂ (z⁻¹) := fun a => tr (IsAlgebraic.inv_iff.mp a)
  obtain ⟨O,base,out⟩ := place_over_field ℂ ti
  obtain ⟨e,eq,_,zero⟩ := pole_inverse out
  have he := eq_inv_of_mul_eq_one_left eq
  rw [inv_inv] at he
  exact ⟨O,base,⟨e,he,zero⟩,nz,rate⟩

namespace ClockPlace
variable (g : ClockPlace O z c)
include g

theorem polynomial (p : ℂ[X]) :
    Reduces O (aeval z p) (putConstant g.base (p.eval 0)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,eval_C]
    exact g.base.specialize a
  | add p q hp hq =>
    rw [map_add,eval_add,map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,eval_mul,eval_X,mul_zero,map_zero]
    simpa only [mul_zero] using ih.mul g.small

theorem polynomial_rate (p : ℂ[X]) : Reduces O (δ (aeval z p)) 0 := by
  rw [Derivation.map_aeval,smul_eq_mul,g.rate]
  simpa only [mul_zero] using
    (g.polynomial (derivative p)).mul ((g.base.specialize c).mul g.small)

private theorem factor (p : ℂ[X]) (np : p ≠ 0) :
    ∃ (n : ℕ) (a : K) (b : ℂ), b ≠ 0 ∧ aeval z p = z^n * a ∧
      Reduces O a (putConstant g.base b) ∧ Reduces O (δ a) 0 := by
  obtain ⟨q,eq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd np 0
  have nv : q.eval 0 ≠ 0 := fun ev => nd (dvd_iff_isRoot.mpr ev)
  refine ⟨p.rootMultiplicity 0,aeval z q,q.eval 0,nv,?_,g.polynomial q,g.polynomial_rate q⟩
  exact (congrArg (aeval z) eq).trans (by rw [map_mul,map_pow,map_sub,aeval_X,aeval_C,map_zero,sub_zero])

theorem rational_factor (mem : y ∈ IntermediateField.adjoin ℂ {z}) (ny : y ≠ 0) :
    ∃ (n m : ℕ) (a : K) (b : ℂ), b ≠ 0 ∧ z^m*y = z^n*a ∧
      Reduces O a (putConstant g.base b) ∧ Reduces O (δ a) 0 := by
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ _).mp mem
  have np : p ≠ 0 := by rintro rfl; exact ny (by rw [eq,map_zero,zero_div])
  have nq : q ≠ 0 := by rintro rfl; exact ny (by rw [eq,map_zero,div_zero])
  obtain ⟨n,a,b,nb,ep,ha,da⟩ := g.factor p np
  obtain ⟨m,u,v,nv,eq',hu,du⟩ := g.factor q nq
  have nrv : putConstant g.base v ≠ 0 := (_root_.map_ne_zero _).mpr nv
  have nu := hu.nonzero nrv
  refine ⟨n,m,a/u,b/v,div_ne_zero nb nv,?_,?_,?_⟩
  · rw [eq,ep,eq']
    have nz := g.nz
    field_simp [nz,nu]
    ring
  · rw [map_div₀]
    exact ha.div hu nrv
  · rw [deriv_div δ _ _ nu]
    have test := ((da.mul hu).sub (ha.mul du)).div (hu.pow 2) (pow_ne_zero 2 nrv)
    simpa only [zero_mul,mul_zero,sub_zero,zero_div] using test

theorem power_rate (n : ℕ) : δ (z^n) = algebraMap ℂ K ((n:ℂ)*c) * z^n := by
  induction n with
  | zero =>
    rw [pow_zero,Derivation.map_one_eq_zero,Nat.cast_zero,zero_mul,map_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,g.rate,Nat.cast_succ,
      add_mul,one_mul,map_add]
    ring

end ClockPlace
end QSR.Integration.Ord.AxisField.Time
