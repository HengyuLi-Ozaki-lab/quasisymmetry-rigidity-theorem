import QSR.AxisKilling

/-! A polynomial in magnetic derivatives for a finite-order axis obstruction. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation Matrix Set
open scoped ContDiff Topology

def material (B F : Field) (y : V) : V := fderiv ℝ F y (B y)

def axisJerk (B : Field) (y : V) : V :=
  (B y ⬝ᵥ B y) • material B (material B B) y +
  (material B B y ⬝ᵥ material B B y) • B y

def magneticDerivative (B : Field) : ℕ → Field → Field
  | 0, F => F
  | n+1, F => material B (magneticDerivative B n F)

private theorem material_smooth {B F : Field} {x : V} (b : ContDiffAt ℝ ∞ B x)
    (f : ContDiffAt ℝ ∞ F x) : ContDiffAt ℝ ∞ (material B F) x :=
  (f.fderiv_right (m := ∞) (by simp)).clm_apply b

private theorem transported_eq {γ : ℝ → V} {B F H : Field} (hγ : AxisParam γ)
    (tangent : ∀ t, ∃ c : ℝ, B (γ t) = c • deriv γ t)
    (f : ∀ t, DifferentiableAt ℝ F (γ t)) (h : ∀ t, DifferentiableAt ℝ H (γ t))
    (eqn : ∀ t, F (γ t) = H (γ t)) (t : ℝ) :
    material B F (γ t) = material B H (γ t) := by
  have dt := (hγ.1.differentiable (by simp) t).hasDerivAt
  have l := (f t).hasFDerivAt.comp_hasDerivAt t dt
  have r := (h t).hasFDerivAt.comp_hasDerivAt t dt
  have ident : F ∘ γ = H ∘ γ := funext eqn
  rw [ident] at l
  obtain ⟨c,hc⟩ := tangent t
  simp only [material, hc, map_smul, l.unique r]

/-- Every material derivative of the polynomial axis jerk vanishes on every
input axis if any Killing output exists, regardless of the output flux. -/
theorem killing_output_axis_jerk_jets {Ω : Set V} {B u U : Field} {p ψ χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    (output : StrongQS Ω B p χ U) (hK : Killing Ω U)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) (n : ℕ) :
    magneticDerivative B n (axisJerk B) x = 0 := by
  obtain ⟨a,o,_,rotation⟩ := killing_output_axis_velocity hΩ hE input output hK
  obtain ⟨γ,hγ,hin,critical,hdef⟩ := input.flux.axis
  have mem (t : ℝ) := subset_closure (hin (mem_range_self t))
  have zero (t : ℝ) := (critical _ (mem t)).mpr (mem_range_self t)
  have tangent := flux_axis_tangency hΩ hE input.flux hγ hin zero hdef
  have bs (t : ℝ) := smoothAt_of_near hE.smoothB (mem t)
  have bd (t : ℝ) := (bs t).differentiableAt (by simp)
  let A := crossCLM a
  have rv (t : ℝ) := rotation _ (mem t) (zero t)
  have rotD (y : V) : fderiv ℝ (K a o) y = A :=
    ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  have acc (t : ℝ) : material B B (γ t) = A (B (γ t)) := by
    have e := transported_eq (H := K a o) hγ tangent bd
      (fun t => ((crossCLM a).hasFDerivAt.comp (γ t) ((hasFDerivAt_id (γ t)).sub_const o)).differentiableAt) rv t
    simpa only [material,rotD] using e
  have second (t : ℝ) : material B (material B B) (γ t) = A (A (B (γ t))) := by
    have e := transported_eq (H := fun y => A (B y)) hγ tangent
      (fun t => (material_smooth (bs t) (bs t)).differentiableAt (by simp))
      (fun t => A.differentiableAt.comp _ (bd t)) acc t
    have d := (A.hasFDerivAt.comp (γ t) (bd t).hasFDerivAt).fderiv
    change material B (material B B) (γ t) = fderiv ℝ (A ∘ B) (γ t) (B (γ t)) at e
    rw [d] at e
    exact e.trans (congrArg A (acc t))
  have van (t : ℝ) : axisJerk B (γ t) = 0 := by
    let v := B (γ t)
    have orth : a ⬝ᵥ v = 0 := (congrArg (fun y => a ⬝ᵥ y) (rv t)).trans (dot_self_cross _ _)
    have gram := cross_dot_cross a v a v
    rw [orth, zero_mul, sub_zero] at gram
    have dbl : a ×₃ (a ×₃ v) = (a ⬝ᵥ v) • a - (a ⬝ᵥ a) • v := by
      funext i
      fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring
    change (v ⬝ᵥ v) • material B (material B B) (γ t) + (material B B (γ t) ⬝ᵥ material B B (γ t)) • v = 0
    rw [second, acc]
    change (v ⬝ᵥ v) • (a ×₃ (a ×₃ v)) + ((a ×₃ v) ⬝ᵥ (a ×₃ v)) • v = 0
    rw [dbl, orth, zero_smul, zero_sub, smul_neg, smul_smul, gram, mul_comm, neg_add_cancel]
  have js (t : ℝ) : ContDiffAt ℝ ∞ (axisJerk B) (γ t) := by
    have b := bs t
    have w := material_smooth b b
    exact (((dotCLM.contDiff.contDiffAt.comp _ b).clm_apply b).smul (material_smooth b w)).add
      (((dotCLM.contDiff.contDiffAt.comp _ w).clm_apply w).smul b)
  have allOrders (m : ℕ) : ∀ t, ContDiffAt ℝ ∞ (magneticDerivative B m (axisJerk B)) (γ t) ∧
      magneticDerivative B m (axisJerk B) (γ t) = 0 := by
    induction m with
    | zero => exact fun t => ⟨js t, van t⟩
    | succ m ih =>
      intro t
      refine ⟨material_smooth (bs t) (ih t).1,?_⟩
      have e := transported_eq (H := fun _ => (0:V)) hγ tangent
        (fun s => (ih s).1.differentiableAt (by simp)) (fun _ => differentiableAt_const _)
        (fun s => (ih s).2) t
      simpa only [magneticDerivative, material, fderiv_const, ContinuousLinearMap.zero_apply] using e
  obtain ⟨t,rfl⟩ := (critical _ hx).mp hz
  exact (allOrders n t).2

theorem axis_jerk_jet_refutes_ConjectureA {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    {x : V} (hx : x ∈ closure Ω) (hz : grad ψ x = 0) {n : ℕ}
    (obstruction : magneticDerivative B n (axisJerk B) x ≠ 0) : ¬ConjectureA := by
  intro A
  obtain ⟨χ,U,out,kill⟩ := A Ω B p hΩ hE ⟨ψ,u,input⟩
  exact obstruction (killing_output_axis_jerk_jets hΩ hE input out kill hx hz n)

#print axioms killing_output_axis_jerk_jets
#print axioms axis_jerk_jet_refutes_ConjectureA
end QSR.Target
