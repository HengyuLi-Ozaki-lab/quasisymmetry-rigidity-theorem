import QSR.TokamakRealAverage

/-! The actual displacement has zero vector mean in the rotating frame on
   each label fibre, before the physical angular change of variables. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor Set Function MeasureTheory
open scoped Topology ContDiff Interval

/-- Subtracting the actual period average kills the vector integral, without a
componentwise symmetry or an assumption on the angular parametrization. -/
theorem tokamak_flow_mean_displacement_zero {I : Set ℝ} {D : Set (ℝ × ℝ)}
    {T : ℝ} (hT : T ≠ 0) (segment : uIcc 0 T ⊆ I) {F : Cyl → V}
    (smooth : ContDiffOn ℝ ∞ F (I ×ˢ D)) (b o : V) {w : ℝ × ℝ} (hw : w ∈ D) :
    let U := tokamakTurnEquiv b
    let A := tokamakFlowAverage T U o F
    (∫ s in (0:ℝ)..T, (U s).symm (F (s,w) - A (s,w))) = 0 := by
  let U := tokamakTurnEquiv b
  let m := tokamakFlowMean T U o F w
  let G := fun s : ℝ => (U s).symm (F (s,w) - o)
  have gs : ContinuousOn G (uIcc 0 T) := by
    have fs : ContinuousOn (fun s : ℝ => F (s,w)) (uIcc 0 T) :=
      smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨segment hs,hw⟩)
    change ContinuousOn (fun s => tokamakTurn b (-s) (F (s,w) - o)) _
    exact (((tokamakTurn_smooth b).continuous.comp continuous_neg).continuousOn.clm_apply
      (fs.sub continuousOn_const))
  change (∫ s in (0:ℝ)..T, (U s).symm (F (s,w) - (o + U s m))) = 0
  have point (s : ℝ) : (U s).symm (F (s,w) - (o + U s m)) = G s - m := by
    rw [← sub_sub,map_sub,ContinuousLinearEquiv.symm_apply_apply]
  simp_rw [point]
  rw [intervalIntegral.integral_sub gs.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero]
  change (∫ s in (0:ℝ)..T, G s) - T • (T⁻¹ • ∫ s in (0:ℝ)..T, G s) = 0
  rw [smul_smul,mul_inv_cancel₀ hT,one_smul,sub_self]

#print axioms tokamak_flow_mean_displacement_zero
end QSR.Target
