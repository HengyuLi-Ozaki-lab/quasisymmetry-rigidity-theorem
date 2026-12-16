import QSR.Release2.front_coordinates.front_entry
import QSR.Release2.front_coordinates.marked_descent
noncomputable section
namespace QSR.FrontCoordinates.ActualChart
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontEntry QSR.FrontMark QSR.FrontBox
open Set Metric Function Filter
open scoped Topology ContDiff

theorem restrict_radius {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r s : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (c : ActualChart Ω B u p ψ y J r H F)
    (sp : 0<s) (sr : s≤r) : ActualChart Ω B u p ψ y J s H F := by
  have small := ball_subset_ball (x:=(0:ℝ×ℝ)) sr
  have reg := prod_mono (Subset.rfl (s:=J)) small
  have patch : GeneratorFlowPatch Ω u J (ball 0 s) F :=
    ⟨c.patch.timeOpen,c.patch.timeConvex,c.patch.zeroMem,isOpen_ball,
      fun q h => c.patch.inside q (reg h),fun q h => c.patch.regular q (reg h),
      fun q h => c.patch.velocity q (reg h)⟩
  refine ⟨sp,patch,c.smooth.mono reg,c.periodSmooth.mono (Ioo_subset_Ioo (neg_le_neg sr) sr),fun w h => c.returns w (small h),
    fun q h => c.labels q (reg h),fun q h => c.nonsingular q (reg h),c.mark,c.pureCenter,
    c.injective.mono (prod_mono Subset.rfl small),fun w h => c.seam w (small h)⟩

/-- Orient the flux outwards at an original regular stopping level. On a short
two-sided strip, the signed difference of absolute levels is exactly linear. -/
theorem oriented_levels {z α : ℝ} (reg : 0 < |z-α|) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ 0<s*(z-α) ∧ ∀ r : ℝ, |r| < |z-α| → |z+r-α|-|z-α|=s*r := by
  by_cases positive : 0≤z-α
  · refine ⟨1,Or.inl rfl,by simpa [abs_of_nonneg positive] using reg,?_⟩
    intro r h
    rw [abs_of_nonneg positive] at h
    have hr := abs_lt.mp h
    rw [abs_of_nonneg positive,abs_of_nonneg (show 0≤z+r-α by linarith [hr.1])]
    ring
  · have negative : z-α<0 := lt_of_not_ge positive
    refine ⟨-1,Or.inr rfl,by nlinarith,?_⟩
    intro r h
    rw [abs_of_neg negative] at h
    have hr := abs_lt.mp h
    rw [abs_of_neg negative,abs_of_neg (show z+r-α<0 by linarith [hr.2])]
    ring

#print axioms restrict_radius
end QSR.FrontCoordinates.ActualChart
