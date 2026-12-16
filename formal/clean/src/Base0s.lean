import Transport0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

variable {M A : IntermediateField ℂ K} {Y : K}
open Cardinal

theorem free (nz : δ Y ≠ 0) : Transcendental ℂ Y := by
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have e := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {Y})
  have h := IntermediateField.mem_adjoin_simple_self ℂ Y
  rw [e] at h
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp h
  exact nz (by rw [←hb,Derivation.map_algebraMap])

theorem finite_coordinate {n : ℕ} {g : Fin n → K}
    (gen : M = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ M ≤ 1) (inside : Y∈M) (tr : Transcendental ℂ Y) :
    FiniteOver M (IntermediateField.adjoin ℂ {Y}) := by
  let A := IntermediateField.adjoin ℂ {Y}
  have le : A ≤ M := IntermediateField.adjoin_simple_le_iff.mpr inside
  have low : 1 ≤ Algebra.trdeg ℂ A := by
    apply one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro zero
    haveI : Algebra.IsAlgebraic ℂ A := trdeg_eq_zero_iff.mp zero
    have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
    have hx : Y ∈ A := IntermediateField.mem_adjoin_simple_self ℂ Y
    rw [eq] at hx
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact tr (isAlgebraic_algebraMap c)
  have up : Algebra.trdeg ℂ A ≤ Algebra.trdeg ℂ M := by
    letI : Algebra A M := (IntermediateField.inclusion le).toAlgebra
    haveI : IsScalarTower ℂ A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [← trdeg_add_eq (A:=↥M) ℂ A]
    exact le_self_add
  exact finite_base gen le (le_antisymm (rank.trans low) up) (rank.trans (by norm_num))

theorem finite_extension (fin : FiniteOver M A) :
    letI : Algebra A M := (IntermediateField.inclusion fin.1).toAlgebra
    FiniteDimensional A M := by
  letI : Algebra A M := (IntermediateField.inclusion fin.1).toAlgebra
  obtain ⟨E,eq,fd⟩ := fin.2.2
  let f : M →ₗ[A] E := {
    toFun := fun x => ⟨x.val,(show x.val ∈ E.restrictScalars ℂ by rw [eq];exact x.property)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z:E => z.val) h))

def partialD (Y : K) : Derivation ℂ K K := (δ Y)⁻¹ • δ

theorem partial_base (nz : δ Y ≠ 0) :
    Stable (partialD Y) (IntermediateField.adjoin ℂ {Y}) := by
  intro x mem
  apply Fiber.deriv_span le_rfl _ mem
  rintro y (rfl : y = Y)
  rw [partialD, Derivation.smul_apply,smul_eq_mul,inv_mul_cancel₀ nz]
  exact one_mem _

theorem partial_field (inside : Y∈M) (reg : Stable δ M) :
    Stable (partialD Y) M := by
  intro x mem
  rw [partialD, Derivation.smul_apply,smul_eq_mul]
  exact mul_mem (inv_mem (reg _ inside)) (reg _ mem)

variable [Algebra A M] [Fits A M] [FiniteDimensional A M]
theorem partial_trace {D : Derivation ℂ K K} (sd : Stable D A)
    (sD : Stable D M) (x : M) :
    Algebra.trace A M (restricted sD x) = restricted sd (Algebra.trace A M x) := by
  apply commute
  intro c
  apply Subtype.ext
  change D (((algebraMap A M c:M)):K) = ((algebraMap A M (restricted sd c) : M):K)
  rw [Fits.agree,Fits.agree]
  rfl

end QSR.Integration.Ord.AxisField.Lower.Time0s
