import QSR.TokamakPrincipalMatrix
import QSR.TokamakCutoffDecay

/-! Local physical coefficient estimates for the common Carleman weight. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open Filter Set Metric Matrix
open scoped Topology ContDiff
open private physical_norm_bounds from QSR.TokamakCutoffDecay

/-- Exact change of scale of a Fréchet derivative, including its multilinear arguments. -/
theorem tokamak_rescaled_entry_derivative (f : Scalar) (x z : V) {ε : ℝ} (pos : 0 < ε) (k : ℕ) :
    iteratedFDeriv ℝ k (fun w => f (x + ε • w)) z =
      (ε^k) • iteratedFDeriv ℝ k f (x + ε • z) := by
  let e : V ≃L[ℝ] V :=
    { toFun := fun v => ε • v
      invFun := fun v => ε⁻¹ • v
      left_inv := fun v => by simp [smul_smul,pos.ne']
      right_inv := fun v => by simp [smul_smul,pos.ne']
      map_add' := smul_add ε
      map_smul' := fun a v => smul_comm ε a v
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let g : Scalar := fun w => f (x+w)
  have eqn := e.iteratedFDerivWithin_comp_right g
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := V)) (mem_univ (e z)) k
  simp only [preimage_univ, iteratedFDerivWithin_univ] at eqn
  change iteratedFDeriv ℝ k (g ∘ e) z = _
  rw [eqn]
  have shift : iteratedFDeriv ℝ k g (e z) = iteratedFDeriv ℝ k f (x + ε • z) :=
    iteratedFDeriv_comp_add_left k x (e z)
  rw [shift]
  ext1 v
  exact (by simpa [e, ContinuousMultilinearMap.compContinuousLinearMap_apply] using
    (iteratedFDeriv ℝ k f (x+ε • z)).map_smul_univ (fun _ => ε) v)

/-- One physical ball and one constant for all nine entries and all requested
orders. The rescaled estimates are for the derivatives in the new variables. -/
structure TokamakPrincipalScale (A : V → Jet) (x : V) (O : Set V)
    (N : ℕ) (ρ C : ℝ) : Prop where
  radius : 0 < ρ
  constant : 0 < C
  interior : ∀ y, cartLength (y-x) < ρ → y ∈ O
  oscillation : ∀ y, cartLength (y-x) < ρ → ∀ i j,
    |A y i j - (1 : Jet) i j| ≤ C * cartLength (y-x)
  derivatives : ∀ y, cartLength (y-x) < ρ → ∀ i j k, k ≤ N →
    ‖iteratedFDeriv ℝ k (fun w => A w i j) y‖ ≤ C
  rescaled : ∀ ε, 0 < ε → ε < ρ → ∀ z, cartLength z ≤ 1 → ∀ i j,
    |A (x+ε • z) i j - (1 : Jet) i j| ≤ C*ε ∧
    ∀ k, k ≤ N → ‖iteratedFDeriv ℝ k (fun w => A (x+ε • w) i j) z‖ ≤ C*ε^k

/-- Estimates for the very same coefficient witness on any open patch. -/
theorem tokamak_principal_scale_on_patch {A : V → Jet} {x : V} {O : Set V}
    (opened : IsOpen O) (center : x ∈ O) (identity : A x = 1)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) O) (N : ℕ) (order : 1 ≤ N) :
    ∃ ρ C, TokamakPrincipalScale A x O N ρ C := by
  let J := Fin 3 × Fin 3 × Fin (N+1)
  let size (q : J) (y : V) := ‖iteratedFDeriv ℝ q.2.2.val (fun w => A w q.1 q.2.1) y‖
  let C := (∑ q : J, size q x) + 1
  have Cpos : 0 < C := by
    have n : 0 ≤ ∑ q : J, size q x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [C]
    linarith
  have small (q : J) : ∀ᶠ y in 𝓝 x, size q y < C := by
    have ct : ContDiffAt ℝ 1 (iteratedFDeriv ℝ q.2.2.val (fun w => A w q.1 q.2.1)) x :=
      ((smooth q.1 q.2.1).contDiffAt (opened.mem_nhds center)).iteratedFDeriv_right
        (WithTop.coe_le_coe.mpr le_top)
    apply ct.continuousAt.norm.eventually_lt continuousAt_const
    have b : size q x ≤ ∑ q : J, size q x := Finset.single_le_sum
      (fun (r : J) _ => (show 0 ≤ size r x from norm_nonneg _)) (Finset.mem_univ q)
    change size q x < (∑ q : J, size q x) + 1
    linarith
  have insideO : ∀ᶠ y in 𝓝 x, y ∈ O := opened.mem_nhds center
  obtain ⟨ρ,hρ,ball⟩ := Metric.mem_nhds_iff.mp
    (insideO.and (Filter.eventually_all.mpr small))
  have member {y : V} (hy : cartLength (y-x) < ρ) : y ∈ Metric.ball x ρ := by
    rw [mem_ball,dist_eq_norm]
    exact (physical_norm_bounds _).1.trans_lt hy
  have der {y : V} (hy : y ∈ Metric.ball x ρ) (i j : Fin 3) (k : ℕ) (hk : k ≤ N) :
      ‖iteratedFDeriv ℝ k (fun w => A w i j) y‖ ≤ C :=
    ((ball hy).2 (⟨i,j,⟨k,Nat.lt_succ_of_le hk⟩⟩ : J)).le
  have osc {y : V} (hy : y ∈ Metric.ball x ρ) (i j : Fin 3) :
      |A y i j - (1 : Jet) i j| ≤ C * ‖y-x‖ := by
    have bd (w : V) (hw : w ∈ Metric.ball x ρ) : ‖fderiv ℝ (fun t => A t i j) w‖ ≤ C := by
      simpa only [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] using
        der hw i j 1 order
    have h := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => ((smooth i j).contDiffAt (opened.mem_nhds (ball hw).1)).differentiableAt (by simp))
      bd (mem_ball_self hρ) hy
    simpa only [Real.norm_eq_abs,identity] using h
  refine ⟨ρ,C,hρ,Cpos,fun _ hy => (ball (member hy)).1,?_,fun _ hy => der (member hy),?_⟩
  · intro y hy i j
    exact (osc (member hy) i j).trans (mul_le_mul_of_nonneg_left (physical_norm_bounds _).1 Cpos.le)
  · intro ε positive below z unit i j
    have zu := (physical_norm_bounds z).1.trans unit
    have distle : ‖x + ε • z - x‖ ≤ ε := by
      simpa [norm_smul,abs_of_pos positive] using mul_le_mul_of_nonneg_left zu positive.le
    have inside : x+ε • z ∈ Metric.ball x ρ := by
      rw [mem_ball,dist_eq_norm]
      exact distle.trans_lt below
    refine ⟨(osc inside i j).trans (mul_le_mul_of_nonneg_left distle Cpos.le),?_⟩
    intro k hk
    rw [tokamak_rescaled_entry_derivative (fun w => A w i j) x z positive k]
    apply (ContinuousMultilinearMap.opNorm_smul_le (ε^k) (iteratedFDeriv ℝ k (fun w => A w i j) (x+ε • z))).trans
    rw [Real.norm_eq_abs,abs_of_pos (pow_pos positive k),mul_comm C]
    exact mul_le_mul_of_nonneg_left (der inside i j k hk) (pow_nonneg positive.le _)

/-- A single threshold works simultaneously for every smaller scale, every
entry, every unit-ball point, and every derivative through the chosen order. -/
theorem TokamakPrincipalScale.small_rescalings {A : V → Jet} {x : V} {O : Set V}
    {N : ℕ} {ρ C : ℝ} (h : TokamakPrincipalScale A x O N ρ C) {τ : ℝ} (tol : 0 < τ) :
    ∃ r > 0, r ≤ ρ ∧ ∀ ε, 0 < ε → ε < r → ∀ z, cartLength z ≤ 1 → ∀ i j,
       |A (x+ε • z) i j - (1 : Jet) i j| < τ ∧
       ∀ k, 1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (fun w => A (x+ε • w) i j) z‖ < τ := by
  refine ⟨min ρ (min 1 (τ/C)),lt_min h.radius (lt_min zero_lt_one (div_pos tol h.constant)),
    min_le_left _ _,?_⟩
  intro ε pos small z unit i j
  obtain ⟨below,both⟩ := lt_min_iff.mp small
  obtain ⟨one,fraction⟩ := lt_min_iff.mp both
  have gain : C*ε < τ := by simpa [mul_comm] using (lt_div_iff₀ h.constant).mp fraction
  obtain ⟨osc,der⟩ := h.rescaled ε pos below z unit i j
  refine ⟨osc.trans_lt gain,?_⟩
  intro k hk hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have scale : ε^(m+1) ≤ ε := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_right (pow_le_one₀ pos.le one.le (n := m)) pos.le
  exact (der _ hN).trans_lt ((mul_le_mul_of_nonneg_left scale h.constant.le).trans_lt gain)

/-- The estimates hold for the genuine physical outer matrix on its second-order
system patch, at every original magnetic-axis point, to any prescribed finite order. -/
theorem strongQS_axis_principal_scale {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (α η : Scalar) (E : V → TokamakFirstJet →L[ℝ] V), ∀ x ∈ closure Ω, grad ψ x = 0 →
      ∃ O : Set V, x ∈ O ∧ O ⊆ Ω ∧ TokamakSecondOrderPatch O B p α η E ∧
        ∀ N : ℕ, 1 ≤ N → ∃ ρ C, TokamakPrincipalScale (tokamakPrincipalMatrix B p α) x O N ρ C := by
  obtain ⟨α,η,E,axis⟩ := strongQS_axis_principal_matrix ho he hq
  refine ⟨α,η,E,?_⟩
  intro x hx critical
  obtain ⟨identity,O,center,inside,patch,smooth,_⟩ := axis x hx critical
  exact ⟨O,center,inside,patch,tokamak_principal_scale_on_patch patch.openSet center identity smooth⟩

#print axioms tokamak_rescaled_entry_derivative
#print axioms tokamak_principal_scale_on_patch
#print axioms TokamakPrincipalScale.small_rescalings
#print axioms strongQS_axis_principal_scale
end QSR.Target
