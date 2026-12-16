import QSR.FromTarget
import Mathlib.Analysis.Calculus.MeanValue

/-! Interior Euclidean Killing rigidity, differentiated in the target's Cartesian convention. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet Set Filter
open scoped ContDiff Topology

private def jetEntry (i j : Fin 3) : (V →L[ℝ] V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ V (basisVec i))

private theorem deriv_differentiable {Ω : Set V} {U : Field} {x : V}
    (hU : SmoothNear (closure Ω) U) (hx : x ∈ Ω) : DifferentiableAt ℝ (fderiv ℝ U) x :=
  ((smoothAt_of_near hU (subset_closure hx)).fderiv_right (m := 1)
    (by exact WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + 1 ≤ ⊤ from le_top))).differentiableAt le_rfl

private theorem zero_of_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : V →L[ℝ] F) (h : ∀ i, A (basisVec i) = 0) : A = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : ∑ i, v i • basisVec i = v := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  calc
    A v = A (∑ i, v i • basisVec i) := congrArg A hv.symm
    _ = 0 := by simp [map_sum, h]

/-- The actual iterated Fréchet derivative of any smooth Euclidean Killing field vanishes. -/
theorem killing_second_fderiv_eq_zero {Ω : Set V} {U : Field}
    (hΩ : Domain Ω) (hU : SmoothNear (closure Ω) U) (hK : Killing Ω U) {x : V} (hx : x ∈ Ω) :
    fderiv ℝ (fderiv ℝ U) x = 0 := by
  let H := fun i j : Fin 3 => fderiv ℝ (fderiv ℝ U) x (basisVec i) (basisVec j)
  have h₂ : ContDiffAt ℝ 2 U x := (smoothAt_of_near hU (subset_closure hx)).of_le
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hs (i j k : Fin 3) : H i j k = H j i k :=
    congrFun (h₂.isSymmSndFDerivAt (by simp) (basisVec i) (basisVec j)) k
  have hk (i j k : Fin 3) : H i j k + H i k j = 0 := by
    let S := jetEntry j k + jetEntry k j
    have he : (S ∘ fderiv ℝ U) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      have hp := congrFun (congrFun (hK y (subset_closure hy)) j) k
      change ((fieldJet U y j k + fieldJet U y k j) / 2) = 0 at hp
      change fieldJet U y j k + fieldJet U y k j = 0
      linarith
    have hd := congrArg (fun A : V →L[ℝ] ℝ => A (basisVec i)) he.fderiv_eq
    rw [(S.hasFDerivAt.comp x (deriv_differentiable hU hx).hasFDerivAt).fderiv] at hd
    simpa [H, S, jetEntry] using hd
  apply zero_of_basis
  intro i
  apply zero_of_basis
  intro j
  funext k
  change H i j k = 0
  linarith [hk i j k, hk k i j, hk j k i, hs i k j, hs k j i, hs j i k]

/-- In particular the Cartesian curl is the same at every pair of interior points. -/
theorem killing_curl_eq {Ω : Set V} {U : Field}
    (hΩ : Domain Ω) (hU : SmoothNear (closure Ω) U) (hK : Killing Ω U) {x y : V}
    (hx : x ∈ Ω) (hy : y ∈ Ω) : curl (fieldJet U x) = curl (fieldJet U y) := by
  have h := hΩ.isOpen.is_const_of_fderiv_eq_zero hΩ.isConnected.isPreconnected
    (fun z hz => (deriv_differentiable hU hz).differentiableWithinAt)
    (fun z hz => killing_second_fderiv_eq_zero hΩ hU hK hz) hx hy
  unfold fieldJet
  rw [h]

/-- The Fréchet derivative of its curl, as a continuous linear map, vanishes. -/
theorem killing_curl_fderiv_eq_zero {Ω : Set V} {U : Field}
    (hΩ : Domain Ω) (hU : SmoothNear (closure Ω) U) (hK : Killing Ω U) {x : V} (hx : x ∈ Ω) :
    fderiv ℝ (fun y => curl (fieldJet U y)) x = 0 := by
  have h : (fun y => curl (fieldJet U y)) =ᶠ[𝓝 x] (fun _ => curl (fieldJet U x)) := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using killing_curl_eq hΩ hU hK hy hx
  simpa using h.fderiv_eq

#print axioms killing_second_fderiv_eq_zero
#print axioms killing_curl_eq
#print axioms killing_curl_fderiv_eq_zero

end QSR.Target
