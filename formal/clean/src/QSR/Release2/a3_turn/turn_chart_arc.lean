import QSR.Release2.a3_turn.turn_chart
import QSR.Release2.w1.integrating_factor

/-! Angular factorization and a fixed-arc Cramer mark from the original
two-variable scalar values, with no angular derivative factor as input. -/
noncomputable section
namespace QSR.TurnChart
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.FiniteTurn Set Filter
open scoped Topology ContDiff

theorem angular_slice {g : Plane→ℝ} {s t : ℝ} (sg : ContDiffAt ℝ ∞ g (s,t)) :
    HasDerivAt (fun w => g (s,w)) (tangentD g (s,t)) t :=
  (sg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (f:=fun w : ℝ => (s,w)) t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)) rfl

def normalizedRate (v f : Plane→ℝ) (u : Plane) := v u*tangentD f u

private theorem rate_smooth {f v : Plane→ℝ} {u : Plane} (vf : ContDiffAt ℝ ∞ v u) (ff : ContDiffAt ℝ ∞ f u) :
    ContDiffAt ℝ ∞ (normalizedRate v f) u := vf.mul (smooth_tangent ff)

/-- An angular constant H(s) does not need to be differentiated. -/
theorem derivatives_of_values {N : Set Plane} (on' : IsOpen N) {T q v f : Plane→ℝ} {H : ℝ→ℝ}
    (j : ℕ) (ft : ∀ u∈N,ContDiffAt ℝ ∞ T u) (fq : ∀ u∈N,ContDiffAt ℝ ∞ q u)
    (sf : ∀ u∈N,ContDiffAt ℝ ∞ f u) (sv : ∀ u∈N,ContDiffAt ℝ ∞ v u)
    (tv : ∀ u∈N,T u=H u.1+u.1^j*f u)
    (qv : ∀ u∈N,q u=u.1^j*normalizedRate v f u) {u : Plane} (hu : u∈N) :
    tangentD T u=u.1^j*tangentD f u ∧ tangentD q u=u.1^j*tangentD (normalizedRate v f) u := by
  obtain ⟨s,t⟩ := u
  have cont : ContinuousAt (fun w : ℝ => (s,w)) t := continuousAt_const.prodMk continuousAt_id
  have near := cont.tendsto.eventually (on'.mem_nhds hu)
  have et : (fun w : ℝ => T (s,w))=ᶠ[𝓝 t] fun w => H s+s^j*f (s,w) :=
    near.mono fun w hw => tv (s,w) hw
  have eq : (fun w : ℝ => q (s,w))=ᶠ[𝓝 t] fun w => s^j*normalizedRate v f (s,w) :=
    near.mono fun w hw => qv (s,w) hw
  exact ⟨(angular_slice (ft _ hu)).unique ((((angular_slice (sf _ hu)).const_mul (s^j)).const_add (H s)).congr_of_eventuallyEq et),
    (angular_slice (fq _ hu)).unique (((angular_slice (rate_smooth (sv _ hu) (sf _ hu))).const_mul (s^j)).congr_of_eventuallyEq eq)⟩

/-- The entire compact arc and all data are fixed before ε. The endpoints
control p=v f_t, while the mark itself lies on the open arc. -/
theorem fixed_arc_mark {B : Field} {p ψ θ : Scalar} {c : ℝ} {T q v f : Plane→ℝ} {H : ℝ→ℝ}
    {O : Set V} (ch : Presentation B p ψ θ c T q O) {N : Set Plane} (on' : IsOpen N)
    (maps : ∀ x∈O,coords ψ θ c x∈N) (j : ℕ)
    (st : ∀ u∈N,ContDiffAt ℝ ∞ T u) (sq : ∀ u∈N,ContDiffAt ℝ ∞ q u)
    (sf : ∀ u∈N,ContDiffAt ℝ ∞ f u) (sv : ∀ u∈N,ContDiffAt ℝ ∞ v u)
    (tv : ∀ u∈N,T u=H u.1+u.1^j*f u) (qv : ∀ u∈N,q u=u.1^j*normalizedRate v f u)
    {a b : ℝ} (ab : a<b) (arc : ∀ t∈Icc a b,(0,t)∈N)
    (lift : ∀ t∈Ioo a b,∃ x∈O,coords ψ θ c x=(0,t))
    (turn : normalizedRate v f (0,a)=0) (survives : normalizedRate v f (0,b)≠0)
    (nonzero : ∀ t∈Icc a b,v (0,t)≠0 ∧ radialD T (0,t)≠0) {ε : ℝ} (ep : 0<ε) :
    ∃ t∈Ioo a b,∃ x∈O,coords ψ θ c x=(0,t) ∧
      ∃ l m : Scalar, |m x|<ε ∧
        ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ m z ∧ CramerAt B p ψ l m z := by
  let axisLine := fun t : ℝ => ((0:ℝ),t)
  let P := normalizedRate v f ∘ axisLine
  let U := axisLine ⁻¹' N
  have sc : ContDiff ℝ ∞ axisLine := contDiff_const.prodMk contDiff_id
  have ou : IsOpen U := on'.preimage sc.continuous
  have sub : Icc a b⊆U := arc
  have ps (t) (ht : t∈U) : ContDiffAt ℝ ∞ P t :=
    (rate_smooth (sv _ ht) (sf _ ht)).comp t sc.contDiffAt
  obtain ⟨g,sg,eq⟩ := QSR.WeakRelabel.smooth_extension_on_closed isClosed_Icc ou sub
    (fun t ht => (ps t ht).contDiffWithinAt)
  have point (t) (ht : t∈Icc a b) := (eq t ht).self_of_nhds
  have dp (t) (ht : t∈Icc a b) : deriv g t=tangentD (normalizedRate v f) (0,t) :=
    (eq t ht).deriv_eq.trans (angular_slice (rate_smooth (sv _ (arc t ht)) (sf _ (arc t ht)))).deriv
  have amin (k : ℝ→ℝ) (kc : ContinuousOn k (Icc a b)) (nz : ∀t∈Icc a b,k t≠0) :
      ∃ a'>0,∀t∈Icc a b,a'≤|k t| := by
    obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) kc.abs
    exact ⟨_,abs_pos.mpr (nz t ht),fun _ h => m h⟩
  obtain ⟨v₀,vp,vb⟩ := amin (v ∘ axisLine)
    (fun t ht => ((sv _ (arc t ht)).continuousAt.comp sc.continuous.continuousAt).continuousWithinAt)
    (fun t ht => (nonzero t ht).1)
  obtain ⟨t₀,tp,tb⟩ := amin (radialD T ∘ axisLine)
    (fun t ht => ((smooth_radial (st _ (arc t ht))).continuousAt.comp sc.continuous.continuousAt).continuousWithinAt)
    (fun t ht => (nonzero t ht).2)
  have qc : ContinuousOn (radialD q ∘ axisLine) (Icc a b) :=
    fun t ht => ((smooth_radial (sq _ (arc t ht))).continuousAt.comp sc.continuous.continuousAt).continuousWithinAt
  obtain ⟨M,mb⟩ := isCompact_Icc.exists_bound_of_continuousOn qc
  obtain ⟨t,ht,nn,small⟩ := small_cramer_multiplier ab (p:=g) (v:=v ∘ axisLine)
    (F:=tangentD f ∘ axisLine) (T:=radialD T ∘ axisLine) (q:=radialD q ∘ axisLine)
    (sg.of_le (by simp)) ((point a ⟨le_rfl,ab.le⟩).trans turn)
    (fun bad => survives ((point b ⟨ab.le,le_rfl⟩).symm.trans bad))
    (fun t ht => point t (Ioo_subset_Icc_self ht)) vp tp ep (le_max_right M 0)
    (fun t ht => let h := Ioo_subset_Icc_self ht; ⟨vb t h,tb t h,(mb t h).trans (le_max_left ..)⟩)
  obtain ⟨x,hx,xu⟩ := lift t ht
  let W := tangentD (normalizedRate v f)
  let lm := lifts ψ θ c T q (tangentD f) W
  have d : denominator T q (tangentD f) W (coords ψ θ c x)≠0 := by
    rw [dp t (Ioo_subset_Icc_self ht)] at nn
    rw [xu]; exact nn
  have eqD := cramer_on_neighborhood ch j (fun y hy => smooth_tangent (sf _ (maps y hy)))
    (fun y hy => smooth_tangent (rate_smooth (sv _ (maps y hy)) (sf _ (maps y hy))))
    (fun y hy => (derivatives_of_values on' j st sq sf sv tv qv (maps y hy)).1)
    (fun y hy => (derivatives_of_values on' j st sq sf sv tv qv (maps y hy)).2) hx d
  refine ⟨t,ht,x,hx,xu,lm.1,lm.2,?_,eqD⟩
  rw [dp t (Ioo_subset_Icc_self ht)] at small
  change |-tangentD f (coords ψ θ c x)/denominator T q (tangentD f) W (coords ψ θ c x)|<ε
  rw [xu,neg_div,abs_neg]
  exact small

#print axioms derivatives_of_values
#print axioms fixed_arc_mark
end QSR.TurnChart
