import PeriodFactor50

/-! Integer order and logarithmic derivative at a zero of the clock.
A pole is detected by a strictly negative order. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time.ClockPlace
open IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 230000
variable {O : ValuationSubring K} {z y : K} {c : ℂ}
variable (g : ClockPlace O z c)
include g

private theorem power_sum (n : ℕ) (ny : y ≠ 0) :
    δ (z^n*y) / (z^n*y) = algebraMap ℂ K ((n:ℂ)*c) + δ y/y := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,g.power_rate]
  have nz := g.nz
  field_simp [nz,ny]
  ring

theorem order_rate (mem : y ∈ IntermediateField.adjoin ℂ {z}) (ny : y ≠ 0) :
    ∃ n : ℤ, Reduces O (δ y / y) (putConstant g.base ((n:ℂ)*c)) ∧
      (0 < n → Reduces O y 0) ∧
      (n = 0 → ∃ b : ℂ, b ≠ 0 ∧ Reduces O y (putConstant g.base b)) ∧
      (n < 0 → Reduces O y⁻¹ 0) := by
  obtain ⟨n,m,a,b,nb,e,ha,da⟩ := g.rational_factor mem ny
  have rb : putConstant g.base b ≠ 0 := (map_ne_zero _).mpr nb
  have na := ha.nonzero rb
  refine ⟨(n:ℤ)-m,?_,?_,?_,?_⟩
  · have eq := g.power_sum m ny
    rw [e,g.power_sum n na] at eq
    have log : δ y / y = algebraMap ℂ K ((((n:ℤ)-m:ℤ):ℂ)*c) + δ a/a := by
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul,map_sub]
      linear_combination -eq
    rw [log]
    simpa only [zero_div,add_zero] using
      (g.base.specialize ((((n:ℤ)-m:ℤ):ℂ)*c)).add (da.div ha rb)
  · intro pos
    have p : m < n := by omega
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_lt p
    rw [eq,pow_succ,pow_add,mul_assoc,mul_assoc] at e
    have yy := mul_left_cancel₀ (pow_ne_zero m g.nz) e
    rw [yy]
    simpa only [zero_mul,mul_zero] using (g.small.pow k).mul (g.small.mul ha)
  · intro zero
    have p : n = m := by omega
    rw [p] at e
    exact ⟨b,nb,(mul_left_cancel₀ (pow_ne_zero m g.nz) e).symm ▸ ha⟩
  · intro neg
    have p : n < m := by omega
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_lt p
    rw [eq,pow_succ,pow_add,mul_assoc,mul_assoc] at e
    have yy := mul_left_cancel₀ (pow_ne_zero n g.nz) e
    have idn : y⁻¹ = z^k*(z*a⁻¹) := by
      apply (eq_inv_of_mul_eq_one_left _).symm
      rw [← yy]
      have nz := g.nz
      field_simp [nz,ny]
      ring
    rw [idn]
    simpa only [zero_mul,mul_zero] using (g.small.pow k).mul (g.small.mul (ha.inv rb))

omit g in
private theorem not_tiny {x : K} (nx : x ≠ 0) (hx : x ∈ O) (tiny : Reduces O x⁻¹ 0) : False := by
  have er := (Reduces.self (O:=O) ⟨x,hx⟩).mul tiny
  change Reduces O (x*x⁻¹) _ at er
  rw [mul_inv_cancel₀ nx,mul_zero] at er
  exact one_ne_zero ((Reduces.one O).unique er)

theorem regular_rate (mem : y ∈ IntermediateField.adjoin ℂ {z}) (hy : y ∈ O) :
    (∃ b : ℂ, Reduces O y (putConstant g.base b)) ∧ Reduces O (δ y) 0 := by
  by_cases ny : y = 0
  · refine ⟨⟨0,?_⟩,?_⟩
    · rw [ny,map_zero]
      exact Reduces.zero O
    · rw [ny,map_zero]
      exact Reduces.zero O
  obtain ⟨n,d,sp,u,sn⟩ := g.order_rate mem ny
  rw [← div_mul_cancel₀ (δ y) ny]
  rcases lt_trichotomy n 0 with lt|eq|gt
  · exact (not_tiny ny hy (sn lt)).elim
  · obtain ⟨b,_,hb⟩ := u eq
    rw [eq,Int.cast_zero,zero_mul,map_zero] at d
    exact ⟨⟨b,hb⟩,by simpa only [zero_mul] using d.mul hb⟩
  · have small := sp gt
    exact ⟨⟨0,by simpa only [map_zero] using small⟩,by simpa only [mul_zero] using d.mul small⟩

theorem pole_rate (mem : y ∈ IntermediateField.adjoin ℂ {z}) (out : y ∉ O) :
    ∃ n : ℤ, n < 0 ∧ Reduces O (δ y / y) (putConstant g.base ((n:ℂ)*c)) := by
  have ny : y ≠ 0 := by rintro rfl; exact out O.zero_mem
  obtain ⟨n,d,sp,u,_⟩ := g.order_rate mem ny
  refine ⟨n,?_,d⟩
  rcases lt_trichotomy n 0 with lt|eq|gt
  · exact lt
  · obtain ⟨_,_,a,e,_⟩ := u eq
    exact (out (e ▸ a.property)).elim
  · obtain ⟨a,e,_⟩ := sp gt
    exact (out (e ▸ a.property)).elim

end QSR.Integration.Ord.AxisField.Time.ClockPlace
