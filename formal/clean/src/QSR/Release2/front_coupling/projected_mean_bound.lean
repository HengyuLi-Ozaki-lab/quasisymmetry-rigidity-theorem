import QSR.Release2.front_coupling.projected_mean
import QSR.Release2.front_coupling.green_uniform

/-! Constants for angular-mean reconstruction are chosen before any variation.
Only the fixed chart coefficients and the compact radial band enter them. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 800000
variable {T L R : ℝ} {J : Type*} {Q : J→ℝ→ℝ}

/-- A single operator bound for all inputs in a family; even a zero input is allowed. -/
def BandBound (T L R : ℝ) {J : Type*} (Q : J→ℝ→ℝ) (f : J→Cyl) : Prop :=
  ∃ M≥0, ∀ j r, r∈Icc L R → energy T (f j) r≤M*Q j r

namespace BandBound
variable {f g h : J→Cyl}
theorem agree (bound : BandBound T L R Q f)
    (eqn : ∀ j r, r∈Icc L R → ∀ t, g j (r,t)=f j (r,t)) : BandBound T L R Q g := by
  obtain ⟨M,hm,b⟩ := bound
  exact ⟨M,hm,fun j r hr => by simpa only [energy,eqn j r hr] using b j r hr⟩

theorem add (ht : 0<T) (sf : ∀ j, Continuous (f j)) (sg : ∀ j, Continuous (g j))
    (a : BandBound T L R Q f) (b : BandBound T L R Q g) :
    BandBound T L R Q (fun j => f j+g j) := by
  obtain ⟨M,m,z⟩ := a
  obtain ⟨N,n,w⟩ := b
  refine ⟨2*M+2*N,by positivity,fun j r hr => ?_⟩
  have h := energy_combine ht (sf j) (sg j) ((sf j).add (sg j))
    (fun p => by nlinarith only [sq_nonneg (f j p-g j p)]) r
  change energy T (f j+g j) r≤_ at h
  linarith [z j r hr,w j r hr]

theorem sub (ht : 0<T) (sf : ∀ j, Continuous (f j)) (sg : ∀ j, Continuous (g j))
    (a : BandBound T L R Q f) (b : BandBound T L R Q g) :
    BandBound T L R Q (fun j => f j-g j) := by
  obtain ⟨M,m,z⟩ := a
  obtain ⟨N,n,w⟩ := b
  refine ⟨2*M+2*N,by positivity,fun j r hr => ?_⟩
  have h := energy_combine ht (sf j) (sg j) ((sf j).sub (sg j))
    (fun p => by nlinarith only [sq_nonneg (f j p+g j p)]) r
  change energy T (f j-g j) r≤_ at h
  linarith [z j r hr,w j r hr]

theorem mul (ht : 0<T) {k : Cyl} (sk : Continuous k) (sf : ∀ j, Continuous (f j))
    (a : BandBound T L R Q f) : BandBound T L R Q (fun j => k*f j) := by
  obtain ⟨M,m,z⟩ := a
  obtain ⟨N,n,w⟩ := mul_energy_uniform (L:=L) (R:=R) ht sk
  refine ⟨N*M,mul_nonneg n m,fun j r hr => ?_⟩
  rw [mul_assoc]
  exact (w _ (sf j) r hr).trans (mul_le_mul_of_nonneg_left (z j r hr) n)

theorem conv (ht : 0<T) {k : Cyl} (sk : Continuous k) (sf : ∀ j, regular T (f j))
    (a : BandBound T L R Q f) : BandBound T L R Q (fun j => FrontGreen.conv T k (f j)) := by
  obtain ⟨M,m,z⟩ := a
  obtain ⟨N,n,w⟩ := conv_energy_uniform (L:=L) (R:=R) ht sk
  refine ⟨N*M,mul_nonneg n m,fun j r hr => ?_⟩
  rw [mul_assoc]
  exact (w _ (sf j) r hr).trans (mul_le_mul_of_nonneg_left (z j r hr) n)

theorem scaleOn {k : ℝ→ℝ} (sk : ContinuousOn k (Icc L R)) (a : BandBound T L R Q f)
    (ht : 0<T) (eqn : ∀ j r, r∈Icc L R → ∀ t, g j (r,t)=k r*f j (r,t)) : BandBound T L R Q g := by
  obtain ⟨M,m,z⟩ := a
  obtain ⟨N,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn sk
  refine ⟨N^2*M,mul_nonneg (sq_nonneg _) m,fun j r hr => ?_⟩
  have eq : energy T (g j) r=(k r)^2*energy T (f j) r := by
    simp only [energy,eqn j r hr,mul_pow,intervalIntegral.integral_const_mul]
  rw [eq,mul_assoc]
  have norm : |k r|≤N := bd r hr
  have non : 0≤energy T (f j) r := intervalIntegral.integral_nonneg ht.le (fun t _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (norm.trans (le_abs_self _))) non).trans
    (mul_le_mul_of_nonneg_left (z j r hr) (sq_nonneg _))

theorem avg (ht : 0<T) (u : J→Loop T) (b : BandBound T L R Q (fun j => (u j).val)) :
    BandBound T L R Q (fun j => (u j).avg.val) := by
  apply (BandBound.conv (k:=fun _ => 1/T) ht continuous_const
    (fun j => ⟨(u j).smooth,(u j).period⟩) b).agree
  intro j r _ t
  have eq := congrFun (center_eq (g:=(u j).val) ⟨(u j).smooth,(u j).period⟩) (r,t)
  change (u j) (r,t)-(u j).mean r=(u j) (r,t)-FrontGreen.conv T (fun _ => 1/T) (u j).val (r,t) at eq
  exact sub_right_inj.mp eq

theorem center (ht : 0<T) (u : J→Loop T) (b : BandBound T L R Q (fun j => (u j).val)) :
    BandBound T L R Q (fun j => (u j).proj.val) :=
  b.sub ht (fun j => (u j).smooth.continuous) (fun j => (u j).avg.smooth.continuous) (avg ht u b)

end BandBound

/-- Reconstruction of both the missing mean and its radial derivative from
the complete KX identity. A and H are fixed for the whole family. Only the
real angular mean of A on the smaller compact band has to be nonzero. -/
theorem mean_reconstruction_bounds (ht : 0<T) {I : Set ℝ} (op : IsOpen I)
    (band : Icc L R ⊆ I) (A H : Loop T) (nz : ∀ r∈Icc L R, A.mean r≠0)
    (δ s X : J→Loop T) (row : ∀ j r, r∈I → ∀ t, A (r,t)*δ j (r,t)+H (r,t)*s j (r,t)+(X j).dt (r,t)=0)
    (p₀ : BandBound T L R Q (fun j => (δ j).proj.val))
    (p₁ : BandBound T L R Q (fun j => (δ j).proj.dr.val))
    (s₀ : BandBound T L R Q (fun j => (s j).val)) (s₁ : BandBound T L R Q (fun j => (s j).dr.val)) :
    BandBound T L R Q (fun j => (δ j).val) ∧ BandBound T L R Q (fun j => (δ j).dr.val) := by
  let z := fun j => (A.mul (δ j).proj).add (H.mul (s j))
  have z₀ : BandBound T L R Q (fun j => (z j).val) :=
    (p₀.mul ht A.smooth.continuous (fun j => (δ j).proj.smooth.continuous)).add ht
      (fun j => (A.mul (δ j).proj).smooth.continuous) (fun j => (H.mul (s j)).smooth.continuous)
      (s₀.mul ht H.smooth.continuous (fun j => (s j).smooth.continuous))
  have coeff : ContinuousOn (fun r => -(A.mean r)⁻¹) (Icc L R) :=
    (A.mean_smooth.continuous.continuousOn.inv₀ nz).neg
  have m₀ : BandBound T L R Q (fun j => (δ j).avg.val) := by
    apply (BandBound.avg ht z z₀).scaleOn coeff ht
    intro j r hr t
    have h := closed_mean_balance A H (δ j) (s j) (X j) (row j r (band hr))
    change (δ j).mean r= -(A.mean r)⁻¹*(z j).mean r
    rw [show (z j).mean r=_ from Loop.mean_add ..]
    field_simp [nz r hr]
    linear_combination h
  have product₁ (k : Loop T) (f : J→Loop T) (b : BandBound T L R Q (fun j => (f j).val))
      (br : BandBound T L R Q (fun j => (f j).dr.val)) :
      BandBound T L R Q (fun j => (k.mul (f j)).dr.val) := by
    apply ((b.mul ht k.dr.smooth.continuous (fun j => (f j).smooth.continuous)).add ht
      (fun j => (k.dr.mul (f j)).smooth.continuous) (fun j => (k.mul (f j).dr).smooth.continuous)
      (br.mul ht k.smooth.continuous (fun j => (f j).dr.smooth.continuous))).agree
    intro j r _ t
    exact Loop.dr_mul .. 
  have z₁ : BandBound T L R Q (fun j => (z j).dr.val) := by
    apply ((product₁ A (fun j => (δ j).proj) p₀ p₁).add ht (fun j => (A.mul (δ j).proj).dr.smooth.continuous)
      (fun j => (H.mul (s j)).dr.smooth.continuous) (product₁ H s s₀ s₁)).agree
    intro j r _ t
    exact Loop.dr_add ..
  have m₁ : BandBound T L R Q (fun j => (δ j).dr.avg.val) := by
    let k : Cyl := fun p => A.dr.mean p.1
    have sk : Continuous k := A.dr.mean_smooth.continuous.comp continuous_fst
    have b := (BandBound.avg ht (fun j => (z j).dr) z₁).add ht
      (fun j => (z j).dr.avg.smooth.continuous) (fun j => sk.mul (δ j).avg.smooth.continuous)
      (m₀.mul ht sk (fun j => (δ j).avg.smooth.continuous))
    apply b.scaleOn coeff ht
    intro j r hr t
    have h := closed_mean_jet ht A H (δ j) (s j) (X j) op (row j) (band hr)
    have mv : (z j).dr.mean r=(A.mul (δ j).proj).dr.mean r+(H.mul (s j)).dr.mean r := by
      unfold Loop.mean
      simp only [z,Loop.dr_add,intervalIntegral.integral_add
        (((A.mul (δ j).proj).dr.trace_cont r).intervalIntegrable ..)
        (((H.mul (s j)).dr.trace_cont r).intervalIntegrable ..),add_div]
    change (δ j).dr.mean r= -(A.mean r)⁻¹*((z j).dr.mean r+A.dr.mean r*(δ j).mean r)
    rw [mv]
    field_simp [nz r hr]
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
