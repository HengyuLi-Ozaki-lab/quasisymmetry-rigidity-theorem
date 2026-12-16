import FifthExtract

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four

theorem showRow0 (c M t : ℝ) (z : High) (e : Extra) (u v : ℝ) :
    row c M t z e u v 0 =
    (0 + coefL0_0 c M t z e * u^0 + coefL0_1 c M t z e * u^1 + coefL0_2 c M t z e * u^2 + coefL0_3 c M t z e * u^3 + coefL0_4 c M t z e * u^4 + coefL0_5 c M t z e * u^5 + coefL0_6 c M t z e * u^6 + coefL0_7 c M t z e * u^7) + v * (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + coefN0_3 c M t z e * u^3 + coefN0_4 c M t z e * u^4 + coefN0_5 c M t z e * u^5 + coefN0_6 c M t z e * u^6) := by
  unfold row
  rw [cleared_sum]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  rfl

theorem showRow1 (c M t : ℝ) (z : High) (e : Extra) (u v : ℝ) :
    row c M t z e u v 1 =
    (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + 0 * u^3 + 0 * u^4 + 0 * u^5 + 0 * u^6 + 0 * u^7) + v * (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + 0 * u^3 + 0 * u^4 + 0 * u^5 + 0 * u^6) := by
  unfold row
  rw [cleared_sum]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  rfl

theorem showRow2 (c M t : ℝ) (z : High) (e : Extra) (u v : ℝ) :
    row c M t z e u v 2 =
    (0 + 0 * u^0 + 0 * u^1 + coefL2_2 c M t z e * u^2 + coefL2_3 c M t z e * u^3 + coefL2_4 c M t z e * u^4 + coefL2_5 c M t z e * u^5 + coefL2_6 c M t z e * u^6 + coefL2_7 c M t z e * u^7) + v * (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + 0 * u^3 + 0 * u^4 + coefN2_5 c M t z e * u^5 + coefN2_6 c M t z e * u^6) := by
  unfold row
  rw [cleared_sum]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  rfl

theorem showRow3 (c M t : ℝ) (z : High) (e : Extra) (u v : ℝ) :
    row c M t z e u v 3 =
    (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + 0 * u^3 + 0 * u^4 + coefL3_5 c M t z e * u^5 + coefL3_6 c M t z e * u^6 + coefL3_7 c M t z e * u^7) + v * (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + coefN3_3 c M t z e * u^3 + coefN3_4 c M t z e * u^4 + coefN3_5 c M t z e * u^5 + coefN3_6 c M t z e * u^6) := by
  unfold row
  rw [cleared_sum]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  rfl

theorem showRow4 (c M t : ℝ) (z : High) (e : Extra) (u v : ℝ) :
    row c M t z e u v 4 =
    (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + 0 * u^3 + coefL4_4 c M t z e * u^4 + coefL4_5 c M t z e * u^5 + coefL4_6 c M t z e * u^6 + coefL4_7 c M t z e * u^7) + v * (0 + 0 * u^0 + 0 * u^1 + 0 * u^2 + 0 * u^3 + 0 * u^4 + coefN4_5 c M t z e * u^5 + coefN4_6 c M t z e * u^6) := by
  unfold row
  rw [cleared_sum]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  rfl

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
