import QSR.Release2.front_coupling.green_family_bounds

/-! Radial derivative bounds for actual Green integrals with both transverse
labels variable. The finite-cost bound is taken before the variation. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set MeasureTheory
open scoped ContDiff Topology
set_option maxHeartbeats 1000000
variable {T L R : ℝ} {J : Type*} {Q : J→ℝ→ℝ}

def SupJets (T L R : ℝ) {J : Type*} : ℕ → (J→Cyl) → Prop
  | 0,k => SupBound T L R k
  | n+1,k => SupJets T L R n k ∧ SupJets T L R n (fun j => dr (k j))

def BandJets (T L R : ℝ) {J : Type*} (Q : J→ℝ→ℝ) : ℕ → (J→Cyl) → Prop
  | 0,f => BandBound T L R Q f
  | n+1,f => BandJets T L R Q n f ∧ BandJets T L R Q n (fun j => dr (f j))

variable {f h k : J→Cyl}
namespace BandJets
theorem add (ht : 0<T) (sf : ∀ j, regular T (f j)) (sh : ∀ j, regular T (h j)) {n : ℕ}
    (a : BandJets T L R Q n f) (b : BandJets T L R Q n h) : BandJets T L R Q n (fun j => f j+h j) := by
  induction n generalizing f h with
  | zero => exact BandBound.add ht (fun j => (sf j).1.continuous) (fun j => (sh j).1.continuous) a b
  | succ n ih =>
    refine ⟨ih sf sh a.1 b.1,?_⟩
    simp_rw [dr_add (sf _).1 (sh _).1]
    exact ih (fun j => (sf j).dr) (fun j => (sh j).dr) a.2 b.2

theorem sub (ht : 0<T) (sf : ∀ j, regular T (f j)) (sh : ∀ j, regular T (h j)) {n : ℕ}
    (a : BandJets T L R Q n f) (b : BandJets T L R Q n h) : BandJets T L R Q n (fun j => f j-h j) := by
  induction n generalizing f h with
  | zero => exact BandBound.sub ht (fun j => (sf j).1.continuous) (fun j => (sh j).1.continuous) a b
  | succ n ih =>
    refine ⟨ih sf sh a.1 b.1,?_⟩
    simp_rw [dr_sub (sf _).1 (sh _).1]
    exact ih (fun j => (sf j).dr) (fun j => (sh j).dr) a.2 b.2

theorem mul (ht : 0<T) (sk : ∀ j, regular T (k j)) (sf : ∀ j, regular T (f j)) {n : ℕ}
    (u : SupJets T L R n k) (a : BandJets T L R Q n f) : BandJets T L R Q n (fun j => k j*f j) := by
  induction n generalizing k f with
  | zero => exact BandBound.mulFamily ht (fun j => (sk j).1.continuous) (fun j => (sf j).1.continuous) u a
  | succ n ih =>
    refine ⟨ih sk sf u.1 a.1,?_⟩
    simp_rw [dr_mul (sk _).1 (sf _).1]
    exact add ht (fun j => (sk j).dr.mul (sf j)) (fun j => (sk j).mul (sf j).dr)
      (ih (fun j => (sk j).dr) sf u.2 a.1) (ih sk (fun j => (sf j).dr) u.1 a.2)

theorem conv (ht : 0<T) (sk : ∀ j, ContDiff ℝ ∞ (k j)) (sf : ∀ j, regular T (f j)) {n : ℕ}
    (u : SupJets T L R n k) (a : BandJets T L R Q n f) : BandJets T L R Q n (fun j => FrontGreen.conv T (k j) (f j)) := by
  induction n generalizing k f with
  | zero => exact BandBound.convFamily ht (fun j => (sk j).continuous) sf u a
  | succ n ih =>
    refine ⟨ih sk sf u.1 a.1,?_⟩
    simp_rw [dr_conv (sk _) (sf _).1]
    exact add ht (fun j => conv_regular (dr_smooth (sk j)) (sf j)) (fun j => conv_regular (sk j) (sf j).dr)
      (ih (fun j => dr_smooth (sk j)) sf u.2 a.1) (ih sk (fun j => (sf j).dr) u.1 a.2)

theorem center (ht : 0<T) (sf : ∀ j, regular T (f j)) {n : ℕ}
    (a : BandJets T L R Q n f) : BandJets T L R Q n (fun j => FrontGreen.center T (f j)) := by
  induction n generalizing f with
  | zero =>
    let u : J→Loop T := fun j => ⟨f j,(sf j).1,(sf j).2⟩
    exact BandBound.center ht u a
  | succ n ih =>
    refine ⟨ih sf a.1,?_⟩
    simp_rw [dr_center (sf _)]
    exact ih (fun j => (sf j).dr) a.2

theorem row (ht : 0<T) {n : ℕ} (A U : J→Fin 3→Cyl)
    (sA : ∀ j i, regular T (A j i)) (sU : ∀ j i, regular T (U j i))
    (zA : ∀ i, SupJets T L R n (fun j => A j i)) (zU : ∀ i, BandJets T L R Q n (fun j => U j i)) :
    BandJets T L R Q n (fun j => FrontGreen.row (A j) (U j)) := by
  simp only [FrontGreen.row,Fin.sum_univ_three]
  have term (i : Fin 3) := mul ht (fun j => sA j i) (fun j => sU j i) (zA i) (zU i)
  have st (i : Fin 3) := fun j => (sA j i).mul (sU j i)
  exact add ht (fun j => (st 0 j).add (st 1 j)) (st 2)
    (add ht (st 0) (st 1) (term 0) (term 1)) (term 2)

end BandJets

/-- The uniform source jet of order n uses n+1 jets of the inputs and the
real kernel. Every coefficient multiplies the full angular data first. -/
theorem family_source_jets (ht : 0<T) (n : ℕ) (K : J→Cyl) (A D U : J→Fin 3→Cyl)
    (sk : ∀ j, ContDiff ℝ ∞ (K j)) (sa : ∀ j i, regular T (A j i))
    (sd : ∀ j i, regular T (D j i)) (su : ∀ j i, regular T (U j i))
    (uk : SupJets T L R (n+1) K) (ua : ∀ i, SupJets T L R (n+1) (fun j => A j i))
    (ud : ∀ i, SupJets T L R (n+1) (fun j => D j i)) (bu : ∀ i, BandJets T L R Q (n+1) (fun j => U j i)) :
    BandJets T L R Q n (fun j => source T (K j) (FrontGreen.row (A j) (U j)) (dr (FrontGreen.row (D j) (U j)))) := by
  let ca := fun j => row_regular (sa j) (su j)
  let cd := fun j => row_regular (sd j) (su j)
  have ad := BandJets.row ht D U sd su ud bu
  have aa := BandJets.row ht A U sa su ua bu
  have ga := BandJets.conv ht sk (fun j => center_regular (ca j)) uk (BandJets.center ht ca aa)
  exact BandJets.sub ht (fun j => center_regular (cd j).dr) (fun j => (conv_regular (sk j) (center_regular (ca j))).dr)
    (BandJets.center ht (fun j => (cd j).dr) ad.2) ga.2

end QSR.ProjectedTransport
