import QSR.Release2.front_coupling.green_family_compact
import QSR.Release2.front_coupling.projected_mean_theorem

/-! Jointly smooth extensions of one geometric background on each labelled
circle, and a family of all admissible variations on the compact label set. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set Function MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

structure JointBackground (T : ℝ) where
  b : ℝ→Background T
  sa : ContDiff ℝ ∞ (uncurry (fun l => (b l).a))
  sc : ContDiff ℝ ∞ (uncurry (fun l => (b l).C))
  cg : Continuous (uncurry (fun l => (b l).g))
  sA : Joint (fun l => (b l).A.val)
  sH : Joint (fun l => (b l).H.val)
  bθ : Joint (fun l => (b l).bθ.val)
  sS : ∀ i, Joint (fun l => ((b l).S i).val)
  sD : ∀ i, Joint (fun l => ((b l).D i).val)
  sA₀ : ∀ i, Joint (fun l => ((b l).A₀ i).val)
  sN : ∀ i, Joint (fun l => ((b l).N i).val)

namespace JointBackground
variable {T L R : ℝ} (B : JointBackground T)

abbrev Entries (S I : Set ℝ) := (l : S) × Admissible (B.b l) I
abbrev bg {S I : Set ℝ} (j : B.Entries S I) := B.b j.1
abbrev loopData {S I : Set ℝ} (j : B.Entries S I) := j.2.d
abbrev fieldU {S I : Set ℝ} (j : B.Entries S I) := j.2.U
abbrev Jsrc {S I : Set ℝ} (j : B.Entries S I) (i : Fin 3) := (j.2.U i).val
abbrev cost {S I : Set ℝ} (ht : 0<T) (j : B.Entries S I) := dataEnergy T j.2.U (j.2.d.vel ht).val

def kern (l : ℝ) : Cyl := kernel T (B.b l).a (fun r => deriv (B.b l).C r/(B.b l).a r)
theorem smooth_kern (hp : 0<T) : Joint B.kern :=
  joint_kernel hp B.sa ((joint_scalar_deriv B.sc).div B.sa (fun q => (B.b q.1).a_ne q.2))
    (fun l => (B.b l).a_ne)

abbrev rows {S I : Set ℝ} (A : ℝ→Fin 3→Loop T) (j : B.Entries S I) := FrontGreen.row (fun i => (A j.1 i).val) (B.Jsrc j)

theorem admissible_input_jets {S I : Set ℝ} (ht : 0<T) :
    (∀ i, BandJets T L R (fun j : B.Entries S I => firstEnergy T (B.Jsrc j)) 1 (fun j => B.Jsrc j i)) ∧
    (∀ i, BandJets T L R (fun j : B.Entries S I => secondEnergy T (B.Jsrc j)) 2 (fun j => B.Jsrc j i)) := by
  let J := B.Entries S I
  have non (f : Cyl) (r : ℝ) : 0≤energy T f r := intervalIntegral.integral_nonneg ht.le (fun _ _ => sq_nonneg _)
  have z₀ (i : Fin 3) (r : ℝ) (j : J) : energy T (B.Jsrc j i) r+energy T (dr (B.Jsrc j i)) r≤firstEnergy T (B.Jsrc j) r :=
    Finset.single_le_sum (f:=fun i => energy T (B.Jsrc j i) r+energy T (dr (B.Jsrc j i)) r)
      (fun i _ => add_nonneg (non _ r) (non _ r)) (Finset.mem_univ i)
  have z₂ (i : Fin 3) (r : ℝ) (j : J) : energy T (dr (dr (B.Jsrc j i))) r≤secondEnergy T (B.Jsrc j) r :=
    (Finset.single_le_sum (f:=fun i => energy T (dr (dr (B.Jsrc j i))) r) (fun i _ => non _ r)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => add_nonneg (non _ r) (non _ r)))
  have dom₀ (i : Fin 3) (r : ℝ) (j : J) := (le_add_of_nonneg_right (non (dr (B.Jsrc j i)) r)).trans (z₀ i r j)
  have dom₁ (i : Fin 3) (r : ℝ) (j : J) := (le_add_of_nonneg_left (non (B.Jsrc j i) r)).trans (z₀ i r j)
  have up (j : J) (r : ℝ) : firstEnergy T (B.Jsrc j) r ≤ secondEnergy T (B.Jsrc j) r :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => non (dr (dr (B.Jsrc j i))) r)
  constructor
  · intro i
    exact ⟨⟨1,zero_le_one,fun j r _ => by simpa using dom₀ i r j⟩,
      ⟨1,zero_le_one,fun j r _ => by simpa using dom₁ i r j⟩⟩
  · intro i
    exact ⟨⟨⟨1,zero_le_one,fun j r _ => by simpa using (dom₀ i r j).trans (up j r)⟩,
      ⟨1,zero_le_one,fun j r _ => by simpa using (dom₁ i r j).trans (up j r)⟩⟩,
      ⟨⟨1,zero_le_one,fun j r _ => by simpa using (dom₁ i r j).trans (up j r)⟩,
      ⟨1,zero_le_one,fun j r _ => by simpa using z₂ i r j⟩⟩⟩

end JointBackground
end QSR.ProjectedTransport
