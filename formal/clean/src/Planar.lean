import SmoothRows
import Physical

/-! Restrict physical fields to one transverse disk and express them in a fixed
oriented orthonormal frame. No differentiation of the frame in s is used here. -/
noncomputable section
namespace QSR.Physical
open QSR.Target QSR.LocalJet QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Matrix Set Filter
open scoped ContDiff Topology
open private exterior from Physical

structure Axes where
  toMap : V →L[ℝ] Vec ℝ
  dot : ∀ x y : V, QSR.Projection.Gauged.dot (toMap x) (toMap y) = x ⬝ᵥ y
  cross : ∀ x y : V, QSR.Projection.Gauged.cross (toMap x) (toMap y) = toMap (x ×₃ y)

def disp (A : Axes) (F : Z → V) (s : ℝ) (z : Plane) := A.toMap (F (s,z) - F (s,0))
def vel (A : Axes) (F : Z → V) (s : ℝ) (z : Plane) := A.toMap (col F S (s,z))
def mag (A : Axes) (B : Target.Field) (q : ℝ) (F : Z → V) (s : ℝ) (z : Plane) :=
  A.toMap (magnetic B q F (s,z))

variable {Ω : Set V} {B u : Target.Field} {p : Scalar} {q c s : ℝ}
  {F : Z → V} {z : Plane} (A : Axes)

private theorem smooth_components {f : Triple}
    (h : ∀ᶠ y in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ f y) : smoothVec f :=
  ⟨h.mono (fun _ hy => hy.fst),h.mono (fun _ hy => hy.snd.fst),
    h.mono (fun _ hy => hy.snd.snd)⟩

private theorem vecD_map {f : Triple} {L : Plane →L[ℝ] Vec ℝ}
    (d : HasFDerivAt f L z) (v : Plane) : vecD v f z = L v := by
  unfold vecD partialD
  rw [d.fst.fderiv,d.snd.fst.fderiv,d.snd.snd.fderiv]
  rfl

private theorem slice (s : ℝ) (z : Plane) : ContDiffAt ℝ ∞ (fun y : Plane => (s,y)) z :=
  contDiffAt_const.prodMk contDiffAt_id

theorem smooth_disk (he : Equilibrium Ω B p)
    (h : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (s,z) ∧ ContDiffAt ℝ ∞ F (s,z)) :
    smoothVec (disp A F s) ∧ smoothVec (vel A F s) ∧ smoothVec (mag A B q F s) := by
  refine ⟨smooth_components ?_,smooth_components ?_,smooth_components ?_⟩
  · filter_upwards [h] with y hy
    have dp := (hy.2.comp y (slice s y)).sub (contDiffAt_const (c := F (s,0)))
    exact A.toMap.contDiff.contDiffAt.comp y dp
  · filter_upwards [h] with y hy
    have dv := (hy.2.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c := S))
    exact A.toMap.contDiff.contDiffAt.comp y (dv.comp y (slice s y))
  · filter_upwards [h] with y hy
    have db := smoothAt_of_near he.smoothB (subset_closure hy.1.inside)
    have dg := ((db.comp (s,y) hy.2).comp y (slice s y)).const_smul q⁻¹
    exact A.toMap.contDiff.contDiffAt.comp y dg

private theorem disp_vec (sm : ContDiffAt ℝ ∞ F (s,z)) (d : Plane) :
    vecD d (disp A F s) z = A.toMap (col F (0,d) (s,z)) := by
  have pos := (hasFDerivAt_const s z (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have df := ((sm.differentiableAt (by simp)).hasFDerivAt.comp z pos).sub_const (F (s,0))
  exact vecD_map (f := disp A F s) (A.toMap.hasFDerivAt.comp z df) d

theorem disp_X (h : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (s,z) ∧ ContDiffAt ℝ ∞ F (s,z)) :
    vecD (1,0) (disp A F s) =ᶠ[𝓝 0] fun z => A.toMap (col F X (s,z)) := by
  filter_upwards [h] with z hz using disp_vec A hz.2 (1,0)

theorem disp_Y (h : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (s,z) ∧ ContDiffAt ℝ ∞ F (s,z)) :
    vecD (0,1) (disp A F s) =ᶠ[𝓝 0] fun z => A.toMap (col F Y (s,z)) := by
  filter_upwards [h] with z hz using disp_vec A hz.2 (0,1)

private theorem mag_vec (he : Equilibrium Ω B p) (atF : At Ω u c q F (s,z)) (d : Plane) :
    vecD d (mag A B q F s) z =
      A.toMap (q⁻¹ • fderiv ℝ B (F (s,z)) (col F (0,d) (s,z))) := by
  have pos := (hasFDerivAt_const s z (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have df := (atF.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp z pos
  have db := (smoothAt_of_near he.smoothB (subset_closure atF.inside)).differentiableAt (by simp)
  have dm := (db.hasFDerivAt.comp z df).const_smul q⁻¹
  exact vecD_map (f := mag A B q F s) (A.toMap.hasFDerivAt.comp z dm) d

theorem curl_disk (he : Equilibrium Ω B p)
    (h : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (s,z) ∧ ContDiffAt ℝ ∞ F (s,z)) :
    ((fun z => dot (vecD (1,0) (mag A B q F s) z) (vecD (0,1) (disp A F s) z)) -
     (fun z => dot (vecD (0,1) (mag A B q F s) z) (vecD (1,0) (disp A F s) z))) =ᶠ[𝓝 0]
      fun z => transverseCurl B q F (s,z) := by
  filter_upwards [h] with z hz
  rw [Pi.sub_apply,mag_vec A he hz.1,mag_vec A he hz.1,disp_vec A hz.2,disp_vec A hz.2,
    A.dot,A.dot,hz.1.curl_current he,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    ← smul_sub,← eval_fieldJet,← eval_fieldJet,exterior]
  rfl

#print axioms smooth_disk
#print axioms disp_X
#print axioms disp_Y
#print axioms curl_disk
end QSR.Physical
