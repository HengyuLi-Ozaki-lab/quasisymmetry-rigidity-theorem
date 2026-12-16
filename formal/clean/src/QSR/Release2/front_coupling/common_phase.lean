import QSR.Release2.front_coupling.physical_weight

/-! A common, nonradial weight for all test fields near a compact subset of a
regular scalar level. Constants precede both the test and the large parameter. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target Smooth Set Metric
open scoped Topology ContDiff

private def hessSize (s : Smooth) (x : V) := ∑ i,∑ j,|D i (D j s) x|
private theorem form_upper (s : Smooth) (x v : V) : form s x v≤hessSize s x*normSq v := by
  have component (i : Fin 3) : (v i)^2≤normSq v :=
    Finset.single_le_sum (f:=fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have pp (i j : Fin 3) : (abs (v i))*(abs (v j))≤normSq v := by
    nlinarith only [component i,component j,sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
  dsimp only [form,hessSize]
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  calc
    _≤|D i (D j s) x*v i*v j| := le_abs_self _
    _≤_ := by rw [abs_mul,abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (pp i j) (abs_nonneg _)

private theorem compact_upper {S : Set V} (hk : IsCompact S) {f : V→ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈S, f x≤C := by
  obtain ⟨C,bnd⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun x hx => (le_abs_self _).trans ((bnd x hx).trans (le_max_left _ _))⟩

/-- One open collar and one coefficient work for every compact smooth test in that
collar. The only geometric inputs are the actual level and its noncriticality. -/
theorem common_physical_phase (s : Smooth) {K₀ : Set V} (anchor : K₀.Nonempty)
    (compact : IsCompact K₀) (level : ∀ x∈K₀, s x=0) (regular : ∀ x∈K₀, 0<gradSq s x) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ), 0<lam ∧ IsOpen O ∧ K₀⊆O ∧ 0<C ∧ 1≤T ∧
      (∀ x∈O, 1/2<expScale (-lam) s x ∧ expScale (-lam) s x<2) ∧
      ∀ (f : Smooth), CS f → tsupport f.value⊆O → ∀ t≥T,
        let p := expScale (-lam) s
        t^3*weighted t p (square f)+t*weighted t p (gradSq f)+t⁻¹*weighted t p (hessSq f)≤
          C*weighted t p (square (lap f)) := by
  obtain ⟨R,inball⟩ := compact.isBounded.subset_ball (0:V)
  have ballk : IsCompact (closedBall (0:V) R) := isCompact_closedBall ..
  have cs : Continuous (hessSize s) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (D i (D j s)).regular.continuous.abs
  obtain ⟨H,hn,shape⟩ := compact_upper ballk cs
  obtain ⟨x₀,hx₀,minimum⟩ := compact.exists_isMinOn anchor (gradSq s).regular.continuous.continuousOn
  let d := gradSq s x₀/2
  have dp : 0<d := half_pos (regular x₀ hx₀)
  let lam := (8*H+4)/d+1
  have lp : 0<lam := by dsimp [lam]; positivity
  have lg : 1≤lam := by dsimp [lam]; linarith [show 0≤(8*H+4)/d by positivity]
  have strong : 8*lam*H+4≤lam^2*d := by
    have ld : lam*d=(8*H+4)+d := by dsimp [lam]; field_simp
    nlinarith only [congrArg (fun b : ℝ => lam*b) ld,lg,mul_nonneg lp.le dp.le]
  let p := expScale (-lam) s
  let O := ball (0:V) R ∩ {x | d<gradSq s x} ∩ {x | 1/2<p x} ∩ {x | p x<2}
  have op : IsOpen O := ((isOpen_ball.inter (isOpen_lt continuous_const (gradSq s).regular.continuous)).inter
    (isOpen_lt continuous_const p.regular.continuous)).inter (isOpen_lt p.regular.continuous continuous_const)
  have inc : K₀⊆O := by
    intro x h
    have one : p x=1 := by change Real.exp (-lam*s x)=1; simp [level x h]
    exact ⟨⟨⟨inball h,(show d<gradSq s x₀ from half_lt_self (regular x₀ hx₀)).trans_le (minimum h)⟩,
      by change 1/2<p x; rw [one]; norm_num⟩,by change p x<2; rw [one]; norm_num⟩
  obtain ⟨K,kn,b4⟩ := compact_upper ballk (lap (lap p)).regular.continuous
  obtain ⟨G,gn,b1⟩ := compact_upper ballk (gradSq p).regular.continuous
  obtain ⟨J,jn,b2⟩ := compact_upper ballk (hessSq p).regular.continuous
  let c := lam^2*d/4
  let M := 2*lam*H
  let T := max 1 ((8*(M+1)^2+K)/c)
  let a := (3*c)⁻¹
  let b := 4+2*G^2/(3*c)
  let C := a+(1/2+2*G*a)+5*(b+G/2+(J+G^2)*a)
  have cp : 0<c := by dsimp [c]; positivity
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have pos : 0<C := by dsimp [C]; positivity
  have inball' {x : V} (h : x∈O) : x∈closedBall (0:V) R := ball_subset_closedBall h.1.1.1
  have hp : PhaseBounds p O c M K :=
    bounds_of_convexification s lp hn strong (fun _ hx => hx.1.1.2.le)
      (fun x hx v => (form_upper s x v).trans (mul_le_mul_of_nonneg_right (shape x (inball' hx)) (normSq_pos v)))
      (fun _ hx => ⟨hx.1.2.le,hx.2.le⟩) (fun x hx => b4 x (inball' hx))
  refine ⟨lam,O,C,T,lp,op,inc,pos,le_max_left _ _,fun _ hx => ⟨hx.1.2,hx.2⟩,?_⟩
  intro f hf supp t ht
  have sc : 8*(M+1)^2+K≤c*t := by
    have := (div_le_iff₀ cp).mp ((le_max_right _ _).trans ht)
    simpa only [mul_comm t c] using this
  exact physical_weighted_laplacian p f hf ((le_max_left _ _).trans ht) cp kn gn jn sc
    ⟨fun x h => hp.gradient x (supp h),fun x h => hp.lower x (supp h),fun x h => hp.normal x (supp h),
     fun x h => hp.fourth x (supp h)⟩ (fun x h => b1 x (inball' (supp h))) (fun x h => b2 x (inball' (supp h)))

/-- The very same phase on tag slices has strict radial decrease on the tube. -/
theorem tag_weight_fall {lam e l l₀ r : ℝ} (lp : 0<lam)
    (thin : 1/2≤Real.exp (-lam*(r+e*(l-l₀)^2))) :
    let φ := fun r : ℝ => Real.exp (-lam*(r+e*(l-l₀)^2))
    HasDerivAt φ (-lam*φ r) r ∧ -lam*φ r≤ -(lam/2) := by
  intro φ
  have d := (((hasDerivAt_id r).add_const (e*(l-l₀)^2)).const_mul (-lam)).exp
  refine ⟨?_,?_⟩
  · convert d using 1
    dsimp [φ]; ring
  · dsimp [φ]; nlinarith [mul_le_mul_of_nonneg_left thin lp.le]

#print axioms common_physical_phase
#print axioms tag_weight_fall
end QSR.FrontCarleman
