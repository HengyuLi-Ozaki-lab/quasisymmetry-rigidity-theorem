import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

open Cardinal

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

/-- At each pole of a one-dimensional field, the chosen base is finite.
It is enough that the ambient valuation contain all the constants. -/
theorem pole_finiteW0 {M : IntermediateField ℂ K}
    {n : ℕ} {g : Fin n → K} (gen : M = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ M ≤ 1) (co : ConstantsIn O) {x : K} (mem : x ∈ M)
    (out : x ∉ O) :
    FiniteOver M (IntermediateField.adjoin (⊥ : IntermediateField ℂ K) {x⁻¹}
      |>.restrictScalars ℂ) := by
  let E := (⊥ : IntermediateField ℂ K)
  let S := IntermediateField.adjoin E {x⁻¹}
  let A := S.restrictScalars ℂ
  have le : A ≤ M := by
    intro z hz
    change z ∈ S at hz
    refine IntermediateField.adjoin_induction E (p:=fun w _ => w ∈ M)
      ?_ (fun c => (show E ≤ M from bot_le) c.property)
      (fun _ _ _ _ ha hb => add_mem ha hb) (fun _ _ h => inv_mem h)
      (fun _ _ _ _ ha hb => mul_mem ha hb) hz
    rintro _ (rfl : _ = x⁻¹)
    exact inv_mem mem
  have low : 1 ≤ Algebra.trdeg ℂ A := by
    apply one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro zero
    haveI : Algebra.IsAlgebraic ℂ A := trdeg_eq_zero_iff.mp zero
    have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
    have hx : x ∈ A := by
      have mx : x⁻¹ ∈ A := IntermediateField.mem_adjoin_simple_self E x⁻¹
      simpa only [inv_inv] using inv_mem mx
    rw [eq] at hx
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact out (co c)
  have up : Algebra.trdeg ℂ A ≤ Algebra.trdeg ℂ M := by
    letI : Algebra A M := (IntermediateField.inclusion le).toAlgebra
    haveI : IsScalarTower ℂ A M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [← trdeg_add_eq (A:=↥M) ℂ A]
    exact le_self_add
  exact finite_base gen le (le_antisymm (rank.trans low) up) (rank.trans (by norm_num))

theorem pole_clockW0 {M : IntermediateField ℂ K}
    {n : ℕ} {g : Fin n → K} (gen : M = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ M ≤ 1) (co : ConstantsIn O) {x : K} (mem : x ∈ M)
    (out : x ∉ O) {μ : K} (reg : μ * δ x / x ∈ O) :
    (∀ z ∈ M, μ * δ z / z ∈ O) ∧ (∀ z ∈ M, z ∈ O → Reduces O (μ * δ z) 0) := by
  let E := (⊥ : IntermediateField ℂ K)
  have inc (z : K) (hz : z ∈ E) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ E) : Reduces O (μ * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  obtain ⟨e,one,_,sm⟩ := pole_inverse out
  have small : Reduces O x⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,sm⟩
  have nx : x ≠ 0 := fun hx => out (hx.symm ▸ O.zero_mem)
  have dt : μ * δ (x⁻¹) / x⁻¹ ∈ O := by
    rw [show μ * δ (x⁻¹) / x⁻¹ = -(μ * δ x / x) by
      rw [Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring]
    exact O.toSubring.neg_mem reg
  have fin := pole_finiteW0 gen rank co mem out
  have log := finite_extension67 x⁻¹ inc (inv_ne_zero nx) small dt
    (fun z hz => as_member (de z hz)) rfl fin
  exact ⟨log,integral_alg75 co fin.1 fin.2.1
    (integral_rat75 co fin.1 inc (inv_ne_zero nx) small rfl de log) log⟩

end QSR.Integration.Ord.AxisField.Lower
