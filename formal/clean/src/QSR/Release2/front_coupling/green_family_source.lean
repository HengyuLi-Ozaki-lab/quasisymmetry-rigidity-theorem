import QSR.Release2.front_coupling.projected_family_background

/-! The actual F and F_r from the Euclidean chart with constants uniform on
the compact pair of transverse labels, before selecting U. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set Function MeasureTheory Filter
open scoped Topology ContDiff
open private SameCircles SameCircles.dr SameCircles.center SameCircles.conv loop_dr from QSR.Release2.front_coupling.green_physical
set_option maxHeartbeats 1000000
variable {T L R : ℝ}
theorem BandBound.changeCost {J : Type*} {P Q : J→ℝ→ℝ} {f : J→Cyl} (b : BandBound T L R P f)
    (grow : ∀ j r, r∈Icc L R → P j r≤Q j r) : BandBound T L R Q f := by
  obtain ⟨M,m,z⟩ := b
  exact ⟨M,m,fun j r hr => (z j r hr).trans (mul_le_mul_of_nonneg_left (grow j r hr) m)⟩

theorem BandJets.changeCost {J : Type*} {P Q : J→ℝ→ℝ} {f : J→Cyl} {n : ℕ} (b : BandJets T L R P n f)
    (grow : ∀ j r, r∈Icc L R → P j r≤Q j r) : BandJets T L R Q n f := by
  induction n generalizing f with
  | zero => exact BandBound.changeCost b grow
  | succ n ih => exact ⟨ih b.1,ih b.2⟩

theorem BandJets.agree {J : Type*} {P : J→ℝ→ℝ} {f g : J→Cyl} {n : ℕ} (b : BandJets T L R P n f)
    (q : ∀ j r, r∈Icc L R → SameCircles r (g j) (f j)) : BandJets T L R P n g := by
  induction n generalizing f g with
  | zero => exact BandBound.agree b (fun j r hr => (q j r hr).self_of_nhds)
  | succ n ih => exact ⟨ih b.1 q,ih b.2 (fun j r hr => (q j r hr).dr)⟩

namespace JointBackground
variable (B : JointBackground T) {S I : Set ℝ}

theorem near_rows (op : IsOpen I) (band : Icc L R⊆I) (j : B.Entries S I) {r : ℝ} (hr : r∈Icc L R) :
    SameCircles r j.2.d.s.val (B.rows (fun l => (B.b l).S) j) ∧
    SameCircles r j.2.d.bs.val (B.rows (fun l => (B.b l).D) j) ∧
    SameCircles r j.2.d.H₀.val (B.rows (fun l => (B.b l).A₀) j) := by
  have near : ∀ᶠ x in 𝓝 r, x∈I := op.mem_nhds (band hr)
  exact ⟨near.mono (fun x hx t => (j.2.sample x hx t).1),near.mono (fun x hx t => (j.2.sample x hx t).2.1),
    near.mono (fun x hx t => (j.2.sample x hx t).2.2)⟩

theorem green_model_germ (ht : 0<T) (op : IsOpen I) (band : Icc L R⊆I)
    (j : B.Entries S I) {r : ℝ} (hr : r∈Icc L R) :
    SameCircles r (j.2.d.F ht).val
      (source T (B.kern j.1) (B.rows (fun l => (B.b l).A₀) j) (dr (B.rows (fun l => (B.b l).D) j))) := by
  have nr := B.near_rows op band j hr
  rw [projected_source_formula j.2.d ht,j.2.fixed.1,j.2.fixed.2]
  filter_upwards [nr.2.1.dr.center (T:=T),((nr.2.2.center (T:=T)).conv (T:=T) (B.kern j.1)).dr] with a ha hb t
  exact congrArg₂ (·-·) (ha t) (hb t)

theorem compact_green_estimates (ht : 0<T) (hs : IsCompact S) (op : IsOpen I) (band : Icc L R⊆I) :
    ∃ M≥0, ∃ N≥0, ∀ l∈S, ∀ j : Admissible (B.b l) I, ∀ r∈Icc L R,
      energy T (j.d.F ht).val r ≤ M*firstEnergy T (fun i => (j.U i).val) r ∧
      energy T (j.d.F ht).dr.val r ≤ N*secondEnergy T (fun i => (j.U i).val) r := by
  let J := B.Entries S I
  let lab := fun j : J => (j.1 : ℝ)
  have mem := fun j : J => j.1.property
  have sr (j : J) : ContDiff ℝ ∞ (B.kern (lab j)) :=
    kernel_smooth ht (B.bg j).smoothA ((contDiff_infty_iff_deriv.mp (B.bg j).smoothC).2.div
      (B.bg j).smoothA (B.bg j).a_ne) (B.bg j).a_ne
  let A := fun (j:J) i => ((B.bg j).A₀ i).val
  let D := fun (j:J) i => ((B.bg j).D i).val
  have sa (j:J) (i:Fin 3) : regular T (A j i) := ⟨((B.bg j).A₀ i).smooth,((B.bg j).A₀ i).period⟩
  have sd (j:J) (i:Fin 3) : regular T (D j i) := ⟨((B.bg j).D i).smooth,((B.bg j).D i).period⟩
  have su (j:J) (i:Fin 3) : regular T (B.Jsrc j i) := ⟨(j.2.U i).smooth,(j.2.U i).period⟩
  have first := (B.admissible_input_jets (S:=S) (I:=I) (L:=L) (R:=R) ht).1
  have second := (B.admissible_input_jets (S:=S) (I:=I) (L:=L) (R:=R) ht).2
  have z (n : ℕ) {Q : J→ℝ→ℝ} (input : ∀ i, BandJets T L R Q (n+1) (fun j => B.Jsrc j i)) :
      BandJets T L R Q n (fun j => (j.2.d.F ht).val) :=
    (family_source_jets ht n (fun j => B.kern (lab j)) A D B.Jsrc sr sa sd su
      (joint_supJets hs (B.smooth_kern ht) lab mem _) (fun i => joint_supJets hs (B.sA₀ i) lab mem _)
      (fun i => joint_supJets hs (B.sD i) lab mem _) input).agree (fun j _ hr => B.green_model_germ ht op band j hr)
  obtain ⟨M,m,z₀⟩ := z 0 first
  obtain ⟨N,n,z₁⟩ := (z 1 second).2
  refine ⟨M,m,N,n,fun l hl j r hr => ⟨z₀ ⟨⟨l,hl⟩,j⟩ r hr,?_⟩⟩
  rw [loop_dr]
  exact z₁ ⟨⟨l,hl⟩,j⟩ r hr

end JointBackground
end QSR.ProjectedTransport
