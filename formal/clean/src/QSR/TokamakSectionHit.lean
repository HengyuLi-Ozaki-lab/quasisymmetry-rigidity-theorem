import QSR.TokamakReturn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A transverse affine section near a known positive hit of the centre
trajectory. Apply the inverse function theorem to (height of the trajectory,
label), retaining C² regularity of the actual flow patch. -/

noncomputable section
namespace QSR.Target
open QSR.LocalJet Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem triangular_equiv (A : ℝ × E →L[ℝ] ℝ) (ha : A (1,0) ≠ 0) :
    ∃ e : (ℝ × E) ≃L[ℝ] (ℝ × E),
      (e : ℝ × E →L[ℝ] ℝ × E) = A.prod (ContinuousLinearMap.snd ℝ ℝ E) := by
  let a := A (1,0)
  let s := ContinuousLinearMap.snd ℝ ℝ E
  let b := A.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let inv := (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ E - b.comp s)).prod s
  have split (t : ℝ) (w : E) : A (t,w) = t * a + A (0,w) := by
    calc
      A (t,w) = A (t • ((1,0) : ℝ × E) + (0,w)) := by simp
      _ = _ := by rw [map_add, map_smul]; rfl
  have left : Function.LeftInverse inv (A.prod s) := by
    rintro ⟨t,w⟩
    apply Prod.ext
    · change a⁻¹ * (A (t,w) - A (0,w)) = t
      rw [split]
      field_simp [show a ≠ 0 from ha]
    · rfl
  have right : Function.RightInverse inv (A.prod s) := by
    rintro ⟨h,w⟩
    apply Prod.ext
    · change A (a⁻¹ * (h - A (0,w)),w) = h
      rw [split]
      field_simp [show a ≠ 0 from ha]
    · rfl
  exact ⟨ContinuousLinearEquiv.equivOfInverse (A.prod s) inv left right, rfl⟩

/-- Near a positive centre return, transversality of the actual generator
constructs the unique local time at which a trajectory meets the affine section
through that centre. The hit points tend to the centre. A positive-radius ball
of labels lies in the given patch with positive C² hit times in its time interval. -/
theorem generator_transverse_section_hit_time [CompleteSpace E]
    {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set E} {F : ℝ × E → V}
    (patch : GeneratorFlowPatch Ω u I D F) {T₀ : ℝ} {w₀ : E} (ht : T₀ ∈ I)
    (hw : w₀ ∈ D) (pos : 0 < T₀) (period : F (T₀,w₀) = F (0,w₀))
    (ell : V →L[ℝ] ℝ) (transverse : ell (u (F (0,w₀))) ≠ 0) :
    ∃ T : E → ℝ, T w₀ = T₀ ∧
      Tendsto (fun w => F (T w,w)) (𝓝 w₀) (𝓝 (F (0,w₀))) ∧
      (∀ᶠ q in 𝓝 (T₀,w₀), ell (F q) = ell (F (0,w₀)) → q.1 = T q.2) ∧
      ∃ ε > 0, Metric.ball w₀ ε ⊆ D ∧ ∀ w ∈ Metric.ball w₀ ε,
        ContDiffAt ℝ 2 T w ∧ 0 < T w ∧ T w ∈ I ∧ ell (F (T w,w)) = ell (F (0,w₀)) := by
  let z := (T₀,w₀)
  let G : ℝ × E → ℝ × E := fun q => (ell (F q), q.2)
  let A := ell.comp (fderiv ℝ F z)
  have reg := patch.regular z ⟨ht,hw⟩
  have sm : ContDiffAt ℝ 2 G z := (ell.contDiff.contDiffAt.comp z reg).prodMk contDiffAt_snd
  have vel : A (1,0) ≠ 0 := by
    change ell (fderiv ℝ F z (1,0)) ≠ 0
    rw [patch.velocity z ⟨ht,hw⟩,show F z = F (0,w₀) from period]
    exact transverse
  obtain ⟨e,he⟩ := triangular_equiv A vel
  have der : HasFDerivAt G (e : ℝ × E →L[ℝ] ℝ × E) z := by
    rw [he]
    exact (ell.hasFDerivAt.comp z (reg.differentiableAt (by norm_num)).hasFDerivAt).prodMk
      hasFDerivAt_snd
  have one : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  let g := sm.localInverse der one
  let γ : E → ℝ × E := Prod.mk (ell (F (0,w₀)))
  have image₀ : γ w₀ = G z := Prod.ext (congrArg ell period.symm) rfl
  have center : g (γ w₀) = z := image₀ ▸ sm.localInverse_apply_image der one
  have sγ : ContDiff ℝ 2 γ := contDiff_const.prodMk contDiff_id
  have sret : ContDiffAt ℝ 2 (g ∘ γ) w₀ :=
    (show ContDiffAt ℝ 2 g (γ w₀) by rw [image₀]; exact sm.to_localInverse der one).comp w₀ sγ.contDiffAt
  let T := fun w => (g (γ w)).1
  have sc : ContDiffAt ℝ 2 T w₀ := contDiffAt_fst.comp w₀ sret
  have T₀eq : T w₀ = T₀ := congrArg Prod.fst center
  have graph : ContinuousAt (fun w => (T w,w)) w₀ := sc.continuousAt.prodMk continuousAt_id
  have graph₀ : (T w₀,w₀) = z := Prod.ext T₀eq rfl
  have hitlim : Tendsto (fun w => F (T w,w)) (𝓝 w₀) (𝓝 (F (0,w₀))) := by
    rw [← period]
    exact reg.continuousAt.tendsto.comp (graph₀ ▸ graph.tendsto)
  have γlim : Tendsto γ (𝓝 w₀) (𝓝 (G z)) := image₀ ▸ sγ.continuous.continuousAt.tendsto
  have strict := sm.hasStrictFDerivAt' der one
  have right : ∀ᶠ w in 𝓝 w₀, G (g (γ w)) = γ w := γlim.eventually strict.eventually_right_inverse
  have hit : ∀ᶠ w in 𝓝 w₀, ell (F (T w,w)) = ell (F (0,w₀)) := by
    filter_upwards [right] with w e'
    have snd : (g (γ w)).2 = w := congrArg Prod.snd e'
    have pair : (T w,w) = g (γ w) := Prod.ext rfl snd.symm
    rw [pair]
    exact congrArg Prod.fst e'
  have unique : ∀ᶠ q in 𝓝 z, ell (F q) = ell (F (0,w₀)) → q.1 = T q.2 := by
    filter_upwards [strict.eventually_left_inverse] with q eqn key
    have shape : G q = γ q.2 := Prod.ext key rfl
    exact congrArg Prod.fst ((congrArg g shape.symm).trans eqn).symm
  have timeLim : Tendsto T (𝓝 w₀) (𝓝 T₀) := T₀eq ▸ sc.continuousAt.tendsto
  have near : ∀ᶠ w in 𝓝 w₀, w ∈ D ∧ ContDiffAt ℝ 2 T w ∧ 0 < T w ∧
      T w ∈ I ∧ ell (F (T w,w)) = ell (F (0,w₀)) := by
    filter_upwards [patch.labelsOpen.mem_nhds hw, sc.eventually (by norm_num),
      timeLim.eventually (Ioi_mem_nhds pos), timeLim.eventually (patch.timeOpen.mem_nhds ht),
      hit] with w hw' smooth positive inside hits using ⟨hw',smooth,positive,inside,hits⟩
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  exact ⟨T,T₀eq,hitlim,unique,ε,hε,fun w h => (ball h).1,fun w h => (ball h).2⟩

#print axioms generator_transverse_section_hit_time
end QSR.Target
