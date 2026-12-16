import AssemblyW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {μ : K} {l : ResidueField O}

theorem nonnegative0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (c : Clock0b h O μ (-1)) {x : K} (mx : x ∈ intrinsic h) (out : x ∉ O)
    (r : Reduces O (μ*δ x/x) l) : ∃ n m : ℕ, n ≠ 0 ∧ (n:ResidueField O)*l = m := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have nx : x ≠ 0 := fun e => out (e.symm ▸ O.zero_mem)
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have fin := pole_finiteW0 (l2.trans f.second_tuple_layer) rank co mj pole
  have nj := c.nj
  have norm := c.norm
  have inc (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (μ * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (μ*δ ((j h)⁻¹)/(j h)⁻¹) (-1) := by
    rw [show μ*δ ((j h)⁻¹)/(j h)⁻¹ = -(μ*δ (j h)/j h) by
      rw [Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring,norm]
    exact (Reduces.one O).neg
  have inv : Reduces O (μ*δ (x⁻¹)/x⁻¹) (-l) := by
    rw [show μ*δ (x⁻¹)/x⁻¹ = -(μ*δ x/x) by
      rw [Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring]
    exact r.neg
  obtain ⟨n,m,hn,hq⟩ := slope75 fin.1 fin.2.1 inc (inv_ne_zero nj) c.sm rfl de
    c.log c.still dt (inv_mem mx) (inv_ne_zero nx) ((O.mem_or_inv_mem _).resolve_left out) inv
  rw [mul_neg,neg_inj] at hq
  exact ⟨n,m,hn,hq⟩

theorem physical_rate0c (c : Clock0b h O μ (-1))
    (w : Reduces O (μ*W h) (-1)) {x : K} (mx : x ∈ intrinsic h) (nx : x ≠ 0)
    (r : Reduces O (μ*δ x/x) l) :
    Reduces O (δ x/(W h*x)) (-l) ∧
    Reduces O (δ (δ x)/(W h^2*x)) (l*(l+1)) := by
  have nw := right_ne_zero_of_mul (w.nonzero (neg_ne_zero.mpr one_ne_zero))
  have z := c.still _ (div_mem (mul_mem c.mem (intrinsic_stable h _ mx)) mx) (as_member r)
  have z2 : Reduces O (μ^2*δ (δ x)/x) (l*(l+1)) := by
    have v := (z.sub (c.dμ.mul r)).add (r.pow 2)
    rw [show (0:ResidueField O) - -1*l+l^2 = l*(l+1) by ring] at v
    convert v using 1
    rw [deriv_div δ _ _ nx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  constructor
  · have p := r.div w (neg_ne_zero.mpr one_ne_zero)
    rw [div_neg,div_one] at p
    convert p using 1
    field_simp [c.ne]
    <;> ring
  · have p := z2.div (w.pow 2) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [neg_sq,one_pow,div_one] at p
    convert p using 1
    field_simp [c.ne]
    <;> ring

end QSR.Integration.Ord.AxisField.Lower
