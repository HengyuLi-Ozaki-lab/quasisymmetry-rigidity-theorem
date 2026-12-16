import QSR.Release2.front_coupling.green_bounds

/-! Radial jet estimates for the exact projected physical source. All spatially varying
coefficients multiply their input before centering or convolution. -/
noncomputable section
namespace QSR.FrontGreen
open Set Function Filter MeasureTheory
open scoped Topology ContDiff

variable {T L R : ℝ} {Q : ℝ → ℝ} {g h k : Cyl}

theorem regular.add (a : regular T g) (b : regular T h) : regular T (g+h) :=
  ⟨a.1.add b.1, fun r => (a.2 r).add (b.2 r)⟩
theorem regular.sub (a : regular T g) (b : regular T h) : regular T (g-h) :=
  ⟨a.1.sub b.1, fun r => (a.2 r).sub (b.2 r)⟩
theorem regular.mul (a : regular T g) (b : regular T h) : regular T (g*h) :=
  ⟨a.1.mul b.1, fun r => (a.2 r).mul (b.2 r)⟩
theorem regular_zero : regular T 0 := ⟨contDiff_const,fun _ _ => rfl⟩

/-- All radial derivatives through order n are bounded by the same comparison function Q. -/
def Jets (T L R : ℝ) (Q : ℝ→ℝ) : ℕ → Cyl → Prop
  | 0, f => Dom T L R Q f
  | n+1, f => Jets T L R Q n f ∧ Jets T L R Q n (dr f)

theorem Jets.add (ht : 0<T) (sg : regular T g) (sh : regular T h) {n : ℕ}
    (a : Jets T L R Q n g) (b : Jets T L R Q n h) : Jets T L R Q n (g+h) := by
  induction n generalizing g h with
  | zero => exact Dom.add ht sg.1.continuous sh.1.continuous a b
  | succ n ih =>
    refine ⟨ih sg sh a.1 b.1,?_⟩
    rw [dr_add sg.1 sh.1]
    exact ih sg.dr sh.dr a.2 b.2

theorem Jets.sub (ht : 0<T) (sg : regular T g) (sh : regular T h) {n : ℕ}
    (a : Jets T L R Q n g) (b : Jets T L R Q n h) : Jets T L R Q n (g-h) := by
  induction n generalizing g h with
  | zero => exact Dom.sub ht sg.1.continuous sh.1.continuous a b
  | succ n ih =>
    refine ⟨ih sg sh a.1 b.1,?_⟩
    rw [dr_sub sg.1 sh.1]
    exact ih sg.dr sh.dr a.2 b.2

theorem Jets.mul (ht : 0<T) (sk : regular T k) (sg : regular T g) {n : ℕ}
    (a : Jets T L R Q n g) : Jets T L R Q n (k*g) := by
  induction n generalizing k g with
  | zero => exact Dom.mul ht sk.1.continuous sg.1.continuous a
  | succ n ih =>
    refine ⟨ih sk sg a.1,?_⟩
    rw [dr_mul sk.1 sg.1]
    exact Jets.add ht (sk.dr.mul sg) (sk.mul sg.dr) (ih sk.dr sg a.1) (ih sk sg.dr a.2)

theorem Jets.conv (ht : 0<T) (sk : ContDiff ℝ ∞ k) (sg : regular T g) {n : ℕ}
    (a : Jets T L R Q n g) : Jets T L R Q n (conv T k g) := by
  induction n generalizing k g with
  | zero => exact Dom.conv ht sk.continuous sg a
  | succ n ih =>
    refine ⟨ih sk sg a.1,?_⟩
    rw [dr_conv sk sg.1]
    exact Jets.add ht (conv_regular (dr_smooth sk) sg) (conv_regular sk sg.dr)
      (ih (dr_smooth sk) sg a.1) (ih sk sg.dr a.2)

theorem Jets.center (ht : 0<T) (sg : regular T g) {n : ℕ} (a : Jets T L R Q n g) :
    Jets T L R Q n (center T g) := by
  rw [center_eq sg]
  exact Jets.sub ht sg (conv_regular contDiff_const sg) a (Jets.conv ht contDiff_const sg a)

private theorem zero_jets (n : ℕ) : Jets T L R Q n 0 := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [energy]⟩
  | succ n ih =>
    have dz : dr (0:Cyl)=0 := by funext p; simp [dr]
    exact ⟨ih,dz.symm ▸ ih⟩

def row {m : ℕ} (A U : Fin m→Cyl) : Cyl := ∑ i, A i*U i

theorem row_regular {m : ℕ} {A U : Fin m → Cyl} (a : ∀ i, regular T (A i))
    (u : ∀ i, regular T (U i)) : regular T (row A U) := by
  unfold row
  apply Finset.sum_induction _ _ (fun _ _ => regular.add) regular_zero
  exact fun i _ => (a i).mul (u i)

private theorem row_jets {m n : ℕ} (ht : 0<T) {A U : Fin m → Cyl}
    (a : ∀ i, regular T (A i)) (u : ∀ i, regular T (U i)) (bound : ∀ i, Jets T L R Q n (U i)) :
    Jets T L R Q n (row A U) := by
  unfold row
  have full : regular T (∑ i, A i*U i) ∧ Jets T L R Q n (∑ i, A i*U i) := by
    apply Finset.sum_induction _ (fun g => regular T g ∧ Jets T L R Q n g)
    · intro v w hv hw
      exact ⟨hv.1.add hw.1,Jets.add ht hv.1 hw.1 hv.2 hw.2⟩
    · exact ⟨regular_zero,zero_jets n⟩
    · exact fun i _ => ⟨(a i).mul (u i),Jets.mul ht (a i) (u i) (bound i)⟩
  exact full.2

/-- Source before choosing particular physical coefficient rows:
P(H1) minus the actual radial derivative of the recovered P(H0). -/
def source (T : ℝ) (kernel H₀ H₁ : Cyl) : Cyl :=
  center T H₁-dr (conv T kernel (center T H₀))

theorem source_jets (ht : 0<T) {K h₀ h₁ : Cyl} (sk : ContDiff ℝ ∞ K) (s₀ : regular T h₀)
    (s₁ : regular T h₁) {n : ℕ} (b₀ : Jets T L R Q (n+1) h₀) (b₁ : Jets T L R Q n h₁) :
    Jets T L R Q n (source T K h₀ h₁) := by
  have c := conv_regular sk (center_regular s₀)
  have z := Jets.conv ht sk (center_regular s₀) (Jets.center ht s₀ b₀)
  exact Jets.sub ht (center_regular s₁) c.dr (Jets.center ht s₁ b₁) z.2

/-- A first-order H1 is allowed. Every coefficient is a full smooth function of (r,θ). -/
def fieldSource {m : ℕ} (T : ℝ) (K : Cyl) (A₀ A₁ D₁ U : Fin m → Cyl) : Cyl :=
  source T K (row A₀ U) (row A₁ U + row D₁ (fun i => dr (U i)))

theorem fieldSource_jets {m n : ℕ} (ht : 0<T) {K : Cyl} (sk : ContDiff ℝ ∞ K)
    {A₀ A₁ D₁ U : Fin m → Cyl}
    (s₀ : ∀ i, regular T (A₀ i)) (s₁ : ∀ i, regular T (A₁ i))
    (sd : ∀ i, regular T (D₁ i)) (su : ∀ i, regular T (U i))
    (bounds : ∀ i, Jets T L R Q (n+1) (U i)) : Jets T L R Q n (fieldSource T K A₀ A₁ D₁ U) := by
  have du := fun i => (su i).dr
  exact source_jets ht sk (row_regular s₀ su) ((row_regular s₁ su).add (row_regular sd du))
    (row_jets ht s₀ su bounds) (Jets.add ht (row_regular s₁ su) (row_regular sd du)
      (row_jets ht s₁ su (fun i => (bounds i).1)) (row_jets ht sd du (fun i => (bounds i).2)))

def firstEnergy {m : ℕ} (T : ℝ) (U : Fin m→Cyl) (r : ℝ) :=
  ∑ i, (energy T (U i) r+energy T (dr (U i)) r)

def secondEnergy {m : ℕ} (T : ℝ) (U : Fin m→Cyl) (r : ℝ) :=
  firstEnergy T U r+∑ i, energy T (dr (dr (U i))) r

private theorem energy_nonneg (ht : 0<T) (g : Cyl) (r : ℝ) : 0≤energy T g r :=
  intervalIntegral.integral_nonneg ht.le (fun _ _ => sq_nonneg _)

private theorem input_jets {m : ℕ} (ht : 0<T) (U : Fin m→Cyl) (i : Fin m) :
    Jets T L R (firstEnergy T U) 1 (U i) ∧ Jets T L R (secondEnergy T U) 2 (U i) := by
  have non := fun f r => energy_nonneg ht f r
  have up (r : ℝ) (j : Fin m) : energy T (U j) r+energy T (dr (U j)) r≤firstEnergy T U r :=
    Finset.single_le_sum (f:=fun i => energy T (U i) r+energy T (dr (U i)) r)
      (fun i _ => add_nonneg (non _ _) (non _ _)) (Finset.mem_univ j)
  have base : Dom T L R (firstEnergy T U) (U i) :=
    ⟨1,zero_le_one,fun r _ => by simpa using (le_add_of_nonneg_right (non (dr (U i)) r)).trans (up r i)⟩
  have first : Dom T L R (firstEnergy T U) (dr (U i)) :=
    ⟨1,zero_le_one,fun r _ => by simpa using (le_add_of_nonneg_left (non (U i) r)).trans (up r i)⟩
  have raises (r : ℝ) : firstEnergy T U r≤secondEnergy T U r :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => non _ _)
  have top : Dom T L R (secondEnergy T U) (dr (dr (U i))) := by
    refine ⟨1,zero_le_one,fun r _ => ?_⟩
    rw [one_mul]
    exact (Finset.single_le_sum (f:=fun j => energy T (dr (dr (U j))) r)
      (fun j _ => non _ _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left
        (Finset.sum_nonneg (fun _ _ => add_nonneg (non _ _) (non _ _))))
  exact ⟨⟨base,first⟩,⟨⟨base.change raises,first.change raises⟩,⟨first.change raises,top⟩⟩⟩

/-- Actual squared L² source bounds; all constants are uniform in the radial coordinate
on the specified compact band. Neither estimate differentiates any physical input in angle. -/
theorem actual_green_source_estimates {m : ℕ} {L R T : ℝ} (ht : 0<T) {a b : ℝ→ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (an : ∀ r, a r≠0)
    {A₀ A₁ D₁ U : Fin m → Cyl}
    (s₀ : ∀ i, regular T (A₀ i)) (s₁ : ∀ i, regular T (A₁ i))
    (sd : ∀ i, regular T (D₁ i)) (su : ∀ i, regular T (U i)) :
    let F := fieldSource T (kernel T a b) A₀ A₁ D₁ U
    Dom T L R (firstEnergy T U) F ∧ Dom T L R (secondEnergy T U) (dr F) := by
  dsimp only
  have sk := kernel_smooth ht sa sb an
  exact ⟨fieldSource_jets (n:=0) ht sk s₀ s₁ sd su (fun i => (input_jets ht U i).1),
    (fieldSource_jets (n:=1) ht sk s₀ s₁ sd su (fun i => (input_jets ht U i).2)).2⟩

#print axioms fieldSource_jets
#print axioms actual_green_source_estimates
end QSR.FrontGreen
