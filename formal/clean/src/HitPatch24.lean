import HitProfile24

/-! The normal parameter and the two physical times give an open patch.
The derivative is tested on the three coordinate lines at time zero. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation
open Set Filter Matrix
open scoped Topology ContDiff
set_option maxHeartbeats 1350000

variable {Ω L : Set V} {B u : Target.Field} {p ψ : Scalar} {w v : V}
  {R : ℝ} {F G : ℝ → V → V}

def hitPatch (F G : ℝ → V → V) (w v : V) (z : V) :=
  F (z 1) (G (z 2) (hitLine w v (z 0)))

theorem patch_smooth (f : BandFlow L B F) (g : BandFlow L u G) (w v : V) :
    ContDiff ℝ ∞ (hitPatch F G w v) := by
  have sm (i : Fin 3) : ContDiff ℝ ∞ (fun z : V => z i) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).contDiff
  exact f.smooth.comp ((sm 1).prodMk (g.smooth.comp ((sm 2).prodMk
    ((hitLine_smooth w v).comp (sm 0)))))

theorem hit_column {P : V → V} (dp : DifferentiableAt ℝ P 0) (y a : V)
    (e : HasDerivAt (fun t : ℝ => P (t • y)) a 0) :
    fderiv ℝ P 0 y = a := by
  have d : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const y)
  have h : HasFDerivAt P (fderiv ℝ P 0) ((0:ℝ) • y) := by rw [zero_smul]; exact dp.hasFDerivAt
  exact (h.comp_hasDerivAt 0 d).unique e

theorem patch_columns (f : BandFlow L B F) (g : BandFlow L u G) (iw : w ∈ L) (v : V) :
    let A := fderiv ℝ (hitPatch F G w v) 0
    A (basisVec 0) = v ∧ A (basisVec 1) = B w ∧ A (basisVec 2) = u w := by
  have dp := (patch_smooth f g w v).differentiable (by simp) 0
  refine ⟨hit_column dp _ _ ?_,hit_column dp _ _ ?_,hit_column dp _ _ ?_⟩
  · have e : (fun t : ℝ => hitPatch F G w v (t • basisVec 0)) = hitLine w v := by
      funext t
      simp [hitPatch,basisVec,Pi.single_apply,g.zero,f.zero]
    rw [e]
    exact hitLine_der _ _
  · have e : (fun t : ℝ => hitPatch F G w v (t • basisVec 1)) = (fun t => F t w) := by
      funext t
      simp [hitPatch,basisVec,Pi.single_apply,hitLine_zero,g.zero]
    rw [e]
    simpa only [f.zero] using f.velocity w iw 0
  · have e : (fun t : ℝ => hitPatch F G w v (t • basisVec 2)) = (fun t => G t w) := by
      funext t
      simp [hitPatch,basisVec,Pi.single_apply,hitLine_zero,f.zero]
    rw [e]
    simpa only [g.zero] using g.velocity w iw 0

theorem patch_open (f : BandFlow L B F) (g : BandFlow L u G) (iw : w ∈ L)
    (hq : StrongQS Ω B p ψ u) (inΩ : w ∈ Ω) (unit : fderiv ℝ ψ w v = 1) :
    Filter.map (hitPatch F G w v) (𝓝 0) = 𝓝 w := by
  let A := fderiv ℝ (hitPatch F G w v) 0
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![v,B w,u w]
  have det : M.det ≠ 0 := by
    rw [show M.det = v ⬝ᵥ (B w ×₃ u w) from (triple_product_eq_det ..).symm,
      hq.crossEq w inΩ,eval_grad,unit]
    exact one_ne_zero
  have onto := Matrix.vecMul_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det))
  obtain ⟨e0,e1,e2⟩ := patch_columns f g iw v
  have full : LinearMap.range A.toLinearMap = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨t,rfl⟩ := onto y
    refine ⟨t 0 • basisVec 0 + t 1 • basisVec 1 + t 2 • basisVec 2,?_⟩
    change A _ = t ᵥ* M
    rw [map_add,map_add,map_smul,map_smul,map_smul,e0,e1,e2,
      Matrix.vecMul_eq_sum,Fin.sum_univ_three]
    rfl
  have m := ((patch_smooth f g w v).contDiffAt (x:=0)).hasStrictFDerivAt (by simp)
  have image : hitPatch F G w v 0 = w := by simp [hitPatch,hitLine_zero,f.zero,g.zero]
  exact (m.map_nhds_eq_of_surj full).trans (congrArg nhds image)

end QSR.DC.Rate
