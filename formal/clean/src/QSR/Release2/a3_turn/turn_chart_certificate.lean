import QSR.Release2.a3_turn.turn_chart_arc
import QSR.Release2.a3_turn.turn_chart_division

/-! A physical magnetic speed and the leading genuine face jet give an
arbitrarily small Cramer mark on one fixed compact end arc. -/
noncomputable section
namespace QSR.TurnChart
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.RotationVariation QSR.FluxTransport QSR.FiniteTurn Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1500000

theorem physical_label_speed {Ω : Set V} {B : Field} {p ψ θ : Scalar} (flux : Flux Ω B p ψ)
    {c : ℝ} {T q : Plane→ℝ} {O : Set V} (ch : Presentation B p ψ θ c T q O)
    {x : V} (hx : x∈O) (hd : x∈Ω) :
    q (coords ψ θ c x)=act (eField B) θ x*tangentD T (coords ψ θ c x) := by
  have germ : totalPressure p B=ᶠ[𝓝 x] T ∘ coords ψ θ c := by
    filter_upwards [ch.op.mem_nhds hx] with y hy using ch.totalValue y hy
  have e0 : fderiv ℝ ψ x (eField B x)=0 := by
    simp only [eField,map_smul,smul_eq_mul,←eval_grad,flux.fieldTangent x hd,mul_zero]
  rw [←ch.rateValue x hx]
  change fderiv ℝ (totalPressure p B) x (eField B x)=_
  rw [germ.fderiv_eq,coord_derivative T (ch.temperature x hx) (ch.flux x hx) (ch.angle x hx),e0]
  simp [act,mul_comm]

/-- All face tests here are expressed in the true radial derivatives of T.
The angular speed v is the actual action e(theta) in the given quotient chart.
Coordinates are required to cover the indicated local rectangle. -/
theorem physical_finite_jet_mark {Ω : Set V} {B : Field} {p ψ θ : Scalar} (flux : Flux Ω B p ψ)
    {c : ℝ} {T q v : Plane→ℝ} {O : Set V} (ch : Presentation B p ψ θ c T q O) (sub : O⊆Ω)
    {r : ℝ} (rp : 0<r) {I : Set ℝ} (op : IsOpen I)
    (image : Set.MapsTo (coords ψ θ c) O (strip r I))
    (onto : Set.SurjOn (coords ψ θ c) O (strip r I))
    (sv : ∀ u∈strip r I,ContDiffAt ℝ ∞ v u)
    (speed : ∀ x∈O,act (eField B) θ x=v (coords ψ θ c x))
    (j : ℕ) {t₀ : ℝ} (tmem : t₀∈I) (flat : ∀ k<j,∀ t∈I,radialJet k T t=radialJet k T t₀)
    {a b : ℝ} (ab : a<b) (arc : Icc a b⊆I)
    (turn : deriv (radialJet j T) a=0) (survives : deriv (radialJet j T) b≠0)
    (nz : ∀ t∈Icc a b,v (0,t)≠0 ∧ radialD T (0,t)≠0) {ε : ℝ} (ep : 0<ε) :
    ∃ t∈Ioo a b,∃ x∈O,coords ψ θ c x=(0,t) ∧
      ∃ l m : Scalar, |m x|<ε ∧
        ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ m z ∧ CramerAt B p ψ l m z := by
  let N := strip r I
  have on' : IsOpen N := isOpen_Ioo.prod op
  have st (u : Plane) (hu : u∈N) : ContDiffAt ℝ ∞ T u := by
    obtain ⟨x,hx,eq⟩ := onto hu
    exact eq ▸ ch.temperature x hx
  have sq (u : Plane) (hu : u∈N) : ContDiffAt ℝ ∞ q u := by
    obtain ⟨x,hx,eq⟩ := onto hu
    exact eq ▸ ch.rate x hx
  have face (t : ℝ) (it : t∈I) : (0,t)∈N := ⟨⟨neg_neg_of_pos rp,rp⟩,it⟩
  obtain ⟨f,sf,tv,lead⟩ := divide_constant_jets_identified j rp op T st tmem flat
  have qf (u : Plane) (hu : u∈N) : q u=u.1^j*normalizedRate v f u := by
    obtain ⟨x,hx,xu⟩ := onto hu
    have rate := physical_label_speed flux ch hx (sub hx)
    rw [speed x hx,xu] at rate
    have line : ContinuousAt (fun t : ℝ => (u.1,t)) u.2 := continuousAt_const.prodMk continuousAt_id
    have g : (fun t : ℝ => T (u.1,t))=ᶠ[𝓝 u.2] fun t => T (u.1,t₀)+u.1^j*f (u.1,t) :=
      (line.tendsto.eventually (on'.mem_nhds hu)).mono fun w hw => tv _ hw
    have df := (angular_slice (st u hu)).unique
      ((((angular_slice (sf u hu)).const_mul (u.1^j)).const_add (T (u.1,t₀))).congr_of_eventuallyEq g)
    rw [rate,df]; unfold normalizedRate; ring
  have dj (t : ℝ) (ht : t∈I) : deriv (radialJet j T) t=(j.factorial:ℝ)*tangentD f (0,t) := by
    have germ : radialJet j T=ᶠ[𝓝 t] fun y => (j.factorial:ℝ)*f (0,y)+radialJet j T t₀ := by
      filter_upwards [op.mem_nhds ht] with u hu
      linarith only [lead u hu]
    exact germ.deriv_eq.trans (((angular_slice (sf _ (face t ht))).const_mul (j.factorial:ℝ)).add_const _).deriv
  have ia := arc (left_mem_Icc.mpr ab.le)
  have ib := arc (right_mem_Icc.mpr ab.le)
  have fa : tangentD f (0,a)=0 := by
    have za := (dj a ia).symm.trans turn
    exact (mul_eq_zero.mp za).resolve_left (by exact_mod_cast Nat.factorial_ne_zero j)
  have fb : tangentD f (0,b)≠0 := fun z => survives (by rw [dj b ib,z,mul_zero])
  apply fixed_arc_mark (H:=fun s => T (s,t₀)) ch on' (fun x hx => image hx) j st sq sf sv tv qf ab
    (fun t ht => face t (arc ht)) (fun t ht => onto (face t (arc (Ioo_subset_Icc_self ht))))
    (by simp [normalizedRate,fa]) (mul_ne_zero (nz b (right_mem_Icc.mpr ab.le)).1 fb) nz ep

#print axioms physical_label_speed
#print axioms physical_finite_jet_mark
end QSR.TurnChart
