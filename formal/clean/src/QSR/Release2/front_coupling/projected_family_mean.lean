import QSR.Release2.front_coupling.green_family_bounds
import QSR.Release2.front_coupling.projected_mean_recovery

/-! Lost mean and radial derivative with coefficients varying over the second
transverse label. Constants use only uniform bounds for the displayed chart
coefficients, their first radial derivatives and the reciprocal mean. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set MeasureTheory Filter
open scoped Topology ContDiff
set_option maxHeartbeats 700000
variable {T L R : ℝ} {J : Type*} {Q : J→ℝ→ℝ}

def ScalarBound (L R : ℝ) {J : Type*} (f : J→ℝ→ℝ) :=
  ∃ M≥0, ∀ j r, r∈Icc L R → |f j r|≤M

theorem compact_scalar_sup {α : Type*} [TopologicalSpace α] {S : Set α} (s : IsCompact S)
    {k : α→ℝ→ℝ} (c : ContinuousOn (Function.uncurry k) (S ×ˢ Icc L R))
    (lab : J→α) (within : ∀ j, lab j∈S) : ScalarBound L R (fun j => k (lab j)) := by
  obtain ⟨M,b⟩ := (s.prod isCompact_Icc).exists_bound_of_continuousOn c
  exact ⟨max 0 M,le_max_left ..,fun j r hr => (b (lab j,r) ⟨within j,hr⟩).trans (le_max_right ..)⟩

theorem scalar_sup_angle {f : J→ℝ→ℝ} (b : ScalarBound L R f) : SupBound T L R (fun j p => f j p.1) := by
  obtain ⟨M,m,v⟩ := b
  exact ⟨M,m,fun j r hr _ _ => v j r hr⟩

structure MeanUniformity (A H : J→Loop T) (L R : ℝ) : Prop where
  A₀ : SupBound T L R fun j => (A j).val
  A₁ : SupBound T L R fun j => (A j).dr.val
  H₀ : SupBound T L R fun j => (H j).val
  H₁ : SupBound T L R fun j => (H j).dr.val
  inverse : ScalarBound L R fun j r => -((A j).mean r)⁻¹
  radialMean : ScalarBound L R fun j r => (A j).dr.mean r

theorem family_mean_bounds (ht : 0<T) {I : Set ℝ} (op : IsOpen I) (band : Icc L R⊆I)
    (A H δ s X : J→Loop T) (coef : MeanUniformity A H L R) (nz : ∀ j r, r∈Icc L R → (A j).mean r≠0)
    (row : ∀ j r, r∈I → ∀ t, A j (r,t)*δ j (r,t)+H j (r,t)*s j (r,t)+(X j).dt (r,t)=0)
    (p₀ : BandBound T L R Q (fun j => (δ j).proj.val)) (p₁ : BandBound T L R Q (fun j => (δ j).proj.dr.val))
    (s₀ : BandBound T L R Q (fun j => (s j).val)) (s₁ : BandBound T L R Q (fun j => (s j).dr.val)) :
    BandBound T L R Q (fun j => (δ j).val) ∧ BandBound T L R Q (fun j => (δ j).dr.val) := by
  let z := fun j => ((A j).mul (δ j).proj).add ((H j).mul (s j))
  have z₀ : BandBound T L R Q (fun j => (z j).val) :=
    (p₀.mulFamily ht (fun j => (A j).smooth.continuous) (fun j => (δ j).proj.smooth.continuous) coef.A₀).add ht
      (fun j => ((A j).mul (δ j).proj).smooth.continuous) (fun j => ((H j).mul (s j)).smooth.continuous)
      (s₀.mulFamily ht (fun j => (H j).smooth.continuous) (fun j => (s j).smooth.continuous) coef.H₀)
  have m₀ : BandBound T L R Q (fun j => (δ j).avg.val) := by
    apply (BandBound.avg ht z z₀).scaleFamily ht coef.inverse
    intro j r hr t
    have h := closed_mean_balance (A j) (H j) (δ j) (s j) (X j) (row j r (band hr))
    change (δ j).mean r= -((A j).mean r)⁻¹*(z j).mean r
    rw [show (z j).mean r=_ from Loop.mean_add ..]
    field_simp [nz j r hr]
    linear_combination h
  have product₁ (k f : J→Loop T) (k₀ : SupBound T L R (fun j => (k j).val))
      (k₁ : SupBound T L R (fun j => (k j).dr.val)) (b : BandBound T L R Q (fun j => (f j).val))
      (br : BandBound T L R Q (fun j => (f j).dr.val)) :
      BandBound T L R Q (fun j => ((k j).mul (f j)).dr.val) := by
    apply ((b.mulFamily ht (fun j => (k j).dr.smooth.continuous) (fun j => (f j).smooth.continuous) k₁).add ht
      (fun j => ((k j).dr.mul (f j)).smooth.continuous) (fun j => ((k j).mul (f j).dr).smooth.continuous)
      (br.mulFamily ht (fun j => (k j).smooth.continuous) (fun j => (f j).dr.smooth.continuous) k₀)).agree
    intro j r _ t
    exact Loop.dr_mul ..
  have z₁ : BandBound T L R Q (fun j => (z j).dr.val) := by
    apply ((product₁ A (fun j => (δ j).proj) coef.A₀ coef.A₁ p₀ p₁).add ht
      (fun j => ((A j).mul (δ j).proj).dr.smooth.continuous)
      (fun j => ((H j).mul (s j)).dr.smooth.continuous) (product₁ H s coef.H₀ coef.H₁ s₀ s₁)).agree
    intro j r _ t
    exact Loop.dr_add ..
  have m₁ : BandBound T L R Q (fun j => (δ j).dr.avg.val) := by
    let k := fun (j:J) (p:ℝ×ℝ) => (A j).dr.mean p.1
    have sk : ∀ j, Continuous (k j) := fun j => (A j).dr.mean_smooth.continuous.comp continuous_fst
    have b := (BandBound.avg ht (fun j => (z j).dr) z₁).add ht
      (fun j => (z j).dr.avg.smooth.continuous) (fun j => (sk j).mul (δ j).avg.smooth.continuous)
      (m₀.mulFamily ht sk (fun j => (δ j).avg.smooth.continuous) (scalar_sup_angle coef.radialMean))
    apply b.scaleFamily ht coef.inverse
    intro j r hr t
    have h := closed_mean_jet ht (A j) (H j) (δ j) (s j) (X j) op (row j) (band hr)
    have mv : (z j).dr.mean r=((A j).mul (δ j).proj).dr.mean r+((H j).mul (s j)).dr.mean r := by
      unfold Loop.mean
      simp only [z,Loop.dr_add,intervalIntegral.integral_add
        ((((A j).mul (δ j).proj).dr.trace_cont r).intervalIntegrable ..)
        ((((H j).mul (s j)).dr.trace_cont r).intervalIntegrable ..),add_div]
    change (δ j).dr.mean r= -((A j).mean r)⁻¹*((z j).dr.mean r+(A j).dr.mean r*(δ j).mean r)
    rw [mv]
    field_simp [nz j r hr]
    linear_combination h
  constructor
  · apply (p₀.add ht (fun j => (δ j).proj.smooth.continuous) (fun j => (δ j).avg.smooth.continuous) m₀).agree
    intro j r _ t
    change δ j (r,t)=(δ j (r,t)-(δ j).mean r)+(δ j).mean r
    ring
  · apply (p₁.add ht (fun j => (δ j).proj.dr.smooth.continuous) (fun j => (δ j).dr.avg.smooth.continuous) m₁).agree
    intro j r _ t
    change (δ j).dr (r,t)=(δ j).proj.dr (r,t)+(δ j).dr.mean r
    rw [Loop.proj_dr ht]
    change _= ((δ j).dr (r,t)-(δ j).dr.mean r)+(δ j).dr.mean r
    ring

end QSR.ProjectedTransport
