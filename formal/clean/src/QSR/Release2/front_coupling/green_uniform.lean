import QSR.Release2.front_coupling.green_source

/-! Uniform operator constants: the witnesses precede every choice of physical variation U. -/
noncomputable section
namespace QSR.FrontGreen
open Set MeasureTheory
open scoped ContDiff

private def size (T : ℝ) : ℕ → Cyl → ℝ → ℝ
  | 0,g,r => energy T g r
  | n+1,g,r => size T n g r+size T n (dr g) r

private theorem size_nonneg {T : ℝ} (ht : 0<T) (n : ℕ) (g : Cyl) (r : ℝ) : 0≤size T n g r := by
  induction n generalizing g with
  | zero => exact intervalIntegral.integral_nonneg ht.le (fun t _ => sq_nonneg _)
  | succ n ih => exact add_nonneg (ih g) (ih (dr g))

private theorem size_signed {T : ℝ} (ht : 0<T) (n : ℕ) {g h : Cyl}
    (sg : regular T g) (sh : regular T h) (r : ℝ) :
    size T n (g+h) r≤2*(size T n g r+size T n h r) ∧
    size T n (g-h) r≤2*(size T n g r+size T n h r) := by
  induction n generalizing g h with
  | zero =>
    simp only [size]
    constructor
    · convert energy_combine ht sg.1.continuous sh.1.continuous (sg.1.add sh.1).continuous
        (fun p => by change (g p+h p)^2≤_; nlinarith only [sq_nonneg (g p-h p)]) r using 1; ring
    · convert energy_combine ht sg.1.continuous sh.1.continuous (sg.1.sub sh.1).continuous
        (fun p => by change (g p-h p)^2≤_; nlinarith only [sq_nonneg (g p+h p)]) r using 1; ring
  | succ n ih =>
    obtain ⟨a,b⟩ := ih sg sh
    obtain ⟨c,d⟩ := ih sg.dr sh.dr
    simp only [size,dr_add sg.1 sh.1,dr_sub sg.1 sh.1]
    constructor <;> linarith

private def OpBound (T L R : ℝ) (n : ℕ) (O : Cyl→Cyl) : Prop :=
  ∃ M≥0, ∀ g, regular T g → ∀ r∈Icc L R, size T n (O g) r≤M*size T n g r

private theorem operator_jets {T L R : ℝ} (ht : 0<T) {α : Type*} (O : α → Cyl → Cyl) (D : α→α)
    (maps : ∀ k g, regular T g → regular T (O k g))
    (law : ∀ k g, regular T g → dr (O k g)=O (D k) g+O k (dr g))
    (base : ∀ k, OpBound T L R 0 (O k)) (n : ℕ) (k : α) : OpBound T L R n (O k) := by
  induction n generalizing k with
  | zero => exact base k
  | succ n ih =>
    obtain ⟨M,m,grow⟩ := ih k
    obtain ⟨N,z,first⟩ := ih (D k)
    refine ⟨3*M+2*N,by positivity,fun g sg r hr => ?_⟩
    simp only [size,law k g sg]
    have both := (size_signed ht n (maps (D k) g sg) (maps k (dr g) sg.dr) r).1
    have lift := mul_nonneg m (size_nonneg ht n g r)
    have lift' := mul_nonneg z (size_nonneg ht n (dr g) r)
    have lift'' := mul_nonneg m (size_nonneg ht n (dr g) r)
    nlinarith only [both,grow g sg r hr,grow (dr g) sg.dr r hr,first g sg r hr,lift,lift',lift'']

private theorem uniform_conv {T L R : ℝ} (ht : 0<T) (n : ℕ) {k : Cyl} (sk : ContDiff ℝ ∞ k) :
    OpBound T L R n (conv T k) :=
  operator_jets ht (α:={f : Cyl // ContDiff ℝ ∞ f}) (fun k => conv T k.val)
    (fun k => ⟨dr k.val,dr_smooth k.prop⟩) (fun k _ sg => conv_regular k.prop sg)
    (fun k _ sg => dr_conv k.prop sg.1) (fun k => conv_energy_uniform ht k.prop.continuous) n ⟨k,sk⟩

private theorem uniform_mul {T L R : ℝ} (ht : 0<T) (n : ℕ) {k : Cyl} (sk : regular T k) :
    OpBound T L R n (fun g => k*g) :=
  operator_jets ht (α:={f : Cyl // regular T f}) (fun k g => k.val*g)
    (fun k => ⟨dr k.val,k.prop.dr⟩) (fun k _ sg => k.prop.mul sg)
    (fun k _ sg => dr_mul k.prop.1 sg.1) (fun k => by
      obtain ⟨M,m,b⟩ := mul_energy_uniform (L:=L) (R:=R) ht k.prop.1.continuous
      exact ⟨M,m,fun g sg => b g sg.1.continuous⟩) n ⟨k,sk⟩

private theorem uniform_center {T L R : ℝ} (ht : 0<T) (n : ℕ) : OpBound T L R n (center T) := by
  let k : Cyl := fun _ => 1/T
  obtain ⟨M,m,bound⟩ := uniform_conv (L:=L) (R:=R) ht n (k:=k) contDiff_const
  refine ⟨2+2*M,by positivity,fun g sg r hr => ?_⟩
  rw [center_eq sg]
  have z := (size_signed ht n sg (conv_regular (k:=k) contDiff_const sg) r).2
  change size T n (g-conv T k g) r≤_
  nlinarith only [z,bound g sg r hr]

private def total {m : ℕ} (T : ℝ) (n : ℕ) (U : Fin m → Cyl) (r : ℝ) := ∑ i, size T n (U i) r

private theorem total_succ {m : ℕ} (T : ℝ) (n : ℕ) (U : Fin m → Cyl) (r : ℝ) :
    total T (n+1) U r=total T n U r+total T n (fun i => dr (U i)) r := by simp [total,size,Finset.sum_add_distrib]

private theorem uniform_row {T L R : ℝ} {m : ℕ} (ht : 0<T) (n : ℕ)
    (A : Fin m → Cyl) (sA : ∀ i, regular T (A i)) :
    ∃ M≥0, ∀ U : Fin m→Cyl, (∀ i, regular T (U i)) → ∀ r∈Icc L R, size T n (row A U) r≤M*total T n U r := by
  have szero (j : ℕ) (r : ℝ) : size T j 0 r=0 := by
    induction j with
    | zero => simp [size,energy]
    | succ j ih => simp only [size,show dr (0:Cyl)=0 from by funext p; simp [dr],ih,add_zero]
  have aux (s : Finset (Fin m)) : ∃ M≥0, ∀ U : Fin m→Cyl, (∀ i, regular T (U i)) →
      (regular T (∑ i ∈ s, A i*U i)) ∧ ∀ r∈Icc L R, size T n (∑ i ∈ s,A i*U i) r≤M*total T n U r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,le_rfl,fun _ _ => by simpa [szero] using (show regular T 0 from regular_zero)⟩
    | @insert i s hi ih =>
      obtain ⟨M,m0,b⟩ := ih
      obtain ⟨N,n0,f⟩ := uniform_mul (L:=L) (R:=R) ht n (sA i)
      refine ⟨2*(N+M),by positivity,fun U su => ?_⟩
      obtain ⟨reg,est⟩ := b U su
      rw [Finset.sum_insert hi]
      refine ⟨((sA i).mul (su i)).add reg,fun r hr => ?_⟩
      have sum := (size_signed ht n ((sA i).mul (su i)) reg r).1
      have le : size T n (U i) r≤total T n U r :=
        Finset.single_le_sum (f:=fun i => size T n (U i) r) (fun _ _ => size_nonneg ht n _ r) (Finset.mem_univ i)
      nlinarith only [sum,est r hr,(f _ (su i) r hr).trans (mul_le_mul_of_nonneg_left le n0)]
  obtain ⟨M,m0,b⟩ := aux Finset.univ
  exact ⟨M,m0,fun U su => (b U su).2⟩

private theorem uniform_source {T L R : ℝ} {m : ℕ} (ht : 0<T) (n : ℕ)
    {K : Cyl} (sk : ContDiff ℝ ∞ K) (A₀ A₁ D₁ : Fin m→Cyl)
    (s₀ : ∀ i, regular T (A₀ i)) (s₁ : ∀ i, regular T (A₁ i)) (sd : ∀ i, regular T (D₁ i)) :
    ∃ M≥0, ∀ U : Fin m→Cyl, (∀ i, regular T (U i)) →
    ∀ r∈Icc L R, size T n (fieldSource T K A₀ A₁ D₁ U) r≤M*total T (n+1) U r := by
  obtain ⟨C₀,c₀,z₀⟩ := uniform_row (L:=L) (R:=R) ht (n+1) A₀ s₀
  obtain ⟨C₁,c₁,z₁⟩ := uniform_row (L:=L) (R:=R) ht n A₁ s₁
  obtain ⟨D,d,zd⟩ := uniform_row (L:=L) (R:=R) ht n D₁ sd
  obtain ⟨E,e,ze⟩ := uniform_center (L:=L) (R:=R) ht n
  obtain ⟨P,p,zp⟩ := uniform_center (L:=L) (R:=R) ht (n+1)
  obtain ⟨G,g,zg⟩ := uniform_conv (L:=L) (R:=R) ht (n+1) sk
  refine ⟨2*(E*(2*(C₁+D))+G*(P*C₀)),by positivity,fun U su r hr => ?_⟩
  let V := fun i => dr (U i)
  have sv := fun i => (su i).dr
  have u : total T n U r≤total T (n+1) U r := by rw [total_succ]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => size_nonneg ht n _ r)
  have v : total T n V r≤total T (n+1) U r := by rw [total_succ]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => size_nonneg ht n _ r)
  let H := row A₁ U + row D₁ V
  let Z := row A₀ U
  have r₁ := row_regular (T:=T) s₁ su
  have rd := row_regular (T:=T) sd sv
  have r₀ := row_regular (T:=T) s₀ su
  have eh : size T n H r ≤ 2*(C₁+D)*total T (n+1) U r := by
    have est := (size_signed ht n r₁ rd r).1
    dsimp only [H]
    nlinarith only [est,(z₁ U su r hr).trans (mul_le_mul_of_nonneg_left u c₁),
      (zd V sv r hr).trans (mul_le_mul_of_nonneg_left v d)]
  have hg := (ze H (r₁.add rd) r hr).trans (mul_le_mul_of_nonneg_left eh e)
  have zp' := (zp Z r₀ r hr).trans (mul_le_mul_of_nonneg_left (z₀ U su r hr) p)
  have z := (zg (center T Z) (center_regular r₀) r hr).trans (mul_le_mul_of_nonneg_left zp' g)
  have main := (size_signed ht n (center_regular (r₁.add rd)) (conv_regular sk (center_regular r₀)).dr r).2
  change size T n (center T H-dr (conv T K (center T Z))) r≤_
  change size T n (center T H-dr (conv T K (center T Z))) r≤_ at main
  change size T n (conv T K (center T Z)) r+size T n (dr (conv T K (center T Z))) r≤_ at z
  nlinarith only [main,hg,z,size_nonneg ht n (conv T K (center T Z)) r]

/-- The two constants depend on the fixed coefficient rows, T, and the compact radial band.
They are quantified *before* the test field. The right sides contain no angular derivatives. -/
theorem uniform_green_source_estimates {T L R : ℝ} {m : ℕ} (ht : 0<T) {a b : ℝ→ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (an : ∀ r, a r≠0)
    (A₀ A₁ D₁ : Fin m→Cyl) (s₀ : ∀ i, regular T (A₀ i))
    (s₁ : ∀ i, regular T (A₁ i)) (sd : ∀ i, regular T (D₁ i)) :
    ∃ M≥0, ∃ N≥0, ∀ U : Fin m→Cyl, (∀ i, regular T (U i)) → ∀ r∈Icc L R,
    let F := fieldSource T (kernel T a b) A₀ A₁ D₁ U
    energy T F r≤M*firstEnergy T U r ∧ energy T (dr F) r≤N*secondEnergy T U r := by
  have sk := kernel_smooth ht sa sb an
  obtain ⟨M,m0,b₀⟩ := uniform_source (L:=L) (R:=R) ht 0 sk A₀ A₁ D₁ s₀ s₁ sd
  obtain ⟨N,n0,b₁⟩ := uniform_source (L:=L) (R:=R) ht 1 sk A₀ A₁ D₁ s₀ s₁ sd
  refine ⟨M,m0,2*N,by positivity,fun U su r hr => ⟨b₀ U su r hr,?_⟩⟩
  have extra : total T 2 U r≤2*secondEnergy T U r := by
    rw [total_succ]
    change firstEnergy T U r+(∑ i, (energy T (dr (U i)) r+energy T (dr (dr (U i))) r))≤_
    rw [Finset.sum_add_distrib]
    simp only [secondEnergy,firstEnergy,Finset.sum_add_distrib]
    have pos (h : Fin m→Cyl) : 0≤∑ i, energy T (h i) r := Finset.sum_nonneg fun _ _ => size_nonneg ht 0 _ r
    linarith only [pos U,pos (fun i => dr (dr (U i)))]
  let F := fieldSource T (kernel T a b) A₀ A₁ D₁ U
  have b := (b₁ U su r hr).trans (mul_le_mul_of_nonneg_left extra n0)
  change energy T F r+energy T (dr F) r≤_ at b
  change energy T (dr F) r≤_
  have non : 0≤energy T F r := size_nonneg ht 0 F r
  nlinarith only [b,non]

#print axioms uniform_green_source_estimates
end QSR.FrontGreen
