import AssemblyW0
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

structure Clock0b (O : ValuationSubring K) (μ : K) (l : ResidueField O) : Prop where
  nj : j h ≠ 0
  sm : Reduces O (j h)⁻¹ 0
  ne : μ ≠ 0
  tiny : Reduces O μ 0
  mem : μ ∈ intrinsic h
  norm : μ * δ (j h) / j h = 1
  dμ : Reduces O (δ μ) l
  rate : ∃ n m : ℕ, n ≠ 0 ∧ (n:ResidueField O) * l = -m
  log : ∀ z ∈ intrinsic h, μ*δ z/z ∈ O
  still : ∀ z ∈ intrinsic h, z ∈ O → Reduces O (μ*δ z) 0

theorem clock0b (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (out : j h ∉ O) (pole : δ (j h) / j h ∉ O) :
    ∃ l, Clock0b h O (j h / δ (j h)) l := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let μ := j h / δ (j h)
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have mm : μ ∈ intrinsic h := div_mem mj (intrinsic_stable h _ mj)
  have np : δ (j h)/j h ≠ 0 := fun e => pole (e.symm ▸ O.zero_mem)
  obtain ⟨nd,nj⟩ := div_ne_zero_iff.mp np
  have ne : μ ≠ 0 := div_ne_zero nj nd
  obtain ⟨e,one,_,tiny⟩ := pole_inverse pole
  have sm : Reduces O μ 0 := ⟨e,by rw [eq_inv_of_mul_eq_one_left one,inv_div],tiny⟩
  obtain ⟨e',one',_,tiny'⟩ := pole_inverse out
  have sj : Reduces O (j h)⁻¹ 0 := ⟨e',eq_inv_of_mul_eq_one_left one',tiny'⟩
  have norm : μ*δ (j h)/j h=1 := by rw [show μ=j h / δ (j h) from rfl, div_mul_cancel₀ _ nd,div_self nj]
  have reg : μ*δ (j h)/j h ∈ O := by rw [norm]; exact O.one_mem
  have gen := l2.trans f.second_tuple_layer
  have fin := pole_finiteW0 gen rank co mj out
  obtain ⟨log,still⟩ := pole_clockW0 gen rank co mj out reg
  obtain ⟨l,dm⟩ := (show ∃ l, Reduces O (μ*δ μ/μ) l from ⟨_,Reduces.self (⟨_,log _ mm⟩ : O)⟩)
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
  have rate := slope75 fin.1 fin.2.1 inc (inv_ne_zero nj) sj rfl de log still dt mm ne (as_member sm) dm
  rw [mul_div_cancel_left₀ _ ne] at dm
  exact ⟨_,nj,sj,ne,sm,mm,norm,dm,rate,log,still⟩

theorem next0b (c : Clock0b h O μ l) (n : ℕ) {v : ResidueField O}
    (p : Reduces O (μ^n * δ^[n] (j h) / j h) v) :
    Reduces O (μ^(n+1) * δ^[n+1] (j h) / j h) ((1-(n:ResidueField O)*l)*v) := by
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have dv := c.still _ (div_mem (mul_mem (pow_mem c.mem n) (seeds δ (k h) (j h) n).2) mj) (as_member p)
  have rn : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have z := dv.add (((Reduces.one O).sub (rn.mul c.dμ)).mul p)
  rw [zero_add] at z
  convert z using 1
  rw [Function.iterate_succ_apply',deriv_div δ _ _ c.nj,Derivation.leibniz,
    Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  rw [show (1:K)-(n:K)*δ μ = (μ * δ (j h)/j h)-(n:K)*δ μ by rw [c.norm]]
  cases n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    field_simp [c.nj]
    ring
  | succ n =>
    rw [Nat.succ_sub_one]
    field_simp [c.nj]
    ring

end QSR.Integration.Ord.AxisField.Lower
