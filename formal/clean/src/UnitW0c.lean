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

theorem pole_rate0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (c : Clock0b h O μ (-1)) {x : K} (mx : x ∈ intrinsic h) (out : x ∉ O) :
    ¬ Reduces O (μ*δ x/x) 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have nx : x ≠ 0 := fun e => out (e.symm ▸ O.zero_mem)
  have nd : δ x ≠ 0 := by
    intro z
    obtain ⟨b,rfl⟩ := (constant_iff x).mp z
    exact out (co b)
  have bd : x/δ x*δ x/x ∈ O := by
    rw [div_mul_cancel₀ _ nd,div_self nx]
    exact O.one_mem
  have log := (pole_clockW0 (l2.trans f.second_tuple_layer) rank co mx out bd).1
  have cj : x/δ x*δ (j h)/j h ∈ O := log _ (intrinsic_jets h 0).2
  intro zero
  have z := zero.mul (Reduces.self (⟨_,cj⟩ : O))
  have e : μ*δ x/x*(x/δ x*δ (j h)/j h) = 1 := by
    rw [show μ*δ x/x*(x/δ x*δ (j h)/j h) = μ*δ (j h)/j h by
      field_simp [nx,nd,c.nj]
      <;> ring,c.norm]
  rw [e,zero_mul] at z
  exact zero_ne_one (z.unique (Reduces.one O))

theorem unit_rate0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (c : Clock0b h O μ (-1)) {x : K} (mx : x ∈ intrinsic h) :
    Reduces O (μ*δ x/x) 0 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro red
    have e : μ*δ (x⁻¹)/x⁻¹ = -(μ*δ x/x) := by
      by_cases nx : x = 0
      · simp [nx]
      rw [Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring
    have inv : Reduces O (μ*δ (x⁻¹)/x⁻¹) 0 := by
      rw [e]
      simpa only [neg_zero] using red.neg
    exact ⟨Classical.byContradiction fun out => pole_rate0c h l2 f rank co c mx out red,
      Classical.byContradiction fun out => pole_rate0c h l2 f rank co c (inv_mem mx) out inv⟩
  · rintro ⟨ix,i⟩
    rw [div_eq_mul_inv]
    simpa only [zero_mul] using (c.still _ mx ix).mul (Reduces.self (⟨_,i⟩ : O))

theorem same_rate0c (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (c : Clock0b h O μ (-1)) {x : K} (mx : x ∈ intrinsic h) (nx : x ≠ 0)
    (r : Reduces O (μ*δ x/x) l) :
    l = 1 ↔ x/j h ∈ O ∧ j h/x ∈ O := by
  have v := r.sub (Reduces.one O)
  have eq : μ*δ (x/j h)/(x/j h) = μ*δ x/x - 1 := by
    rw [deriv_div δ _ _ c.nj,← c.norm]
    field_simp [c.nj]
    ring
  rw [←eq] at v
  have m : x/j h ∈ intrinsic h := div_mem mx (show j h ∈ intrinsic h from (intrinsic_jets h 0).2)
  have test := unit_rate0c h l2 f rank co c m
  rw [inv_div] at test
  rw [← test]
  exact ⟨fun e => by rwa [e,sub_self] at v,fun t => sub_eq_zero.mp (v.unique t)⟩

end QSR.Integration.Ord.AxisField.Lower
