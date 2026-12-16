import QSR.Release2.front_coupling.projected_transport

/-! Reconstructing the lost angular mean from a true rotation-invariant
Cartesian observable.  The formulas use the actual unweighted circle mean. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.CircleEnergy QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open MeasureTheory Filter Set Matrix Function
open scoped ContDiff Topology
open private radial_der angle_der from QSR.Release2.circle_front_linear.circle_energy
open private act_diff rot_deriv from QSR.RotationVariation
set_option maxHeartbeats 700000

namespace Loop
variable {T : ℝ}
def mul (f g : Loop T) : Loop T :=
  ⟨fun q => f q*g q,f.smooth.mul g.smooth,fun r => (f.period r).mul (g.period r)⟩
def avg (f : Loop T) : Loop T :=
  ⟨fun q => f.mean q.1,f.mean_smooth.comp contDiff_fst,fun _ _ => rfl⟩
theorem mean_mul_const (f : Loop T) (r k : ℝ) :
    (∫ t in (0:ℝ)..T, f (r,t)*k)/T=f.mean r*k := by
  rw [intervalIntegral.integral_mul_const]
  unfold mean
  ring
theorem mean_add (f g : Loop T) (r : ℝ) : (f.add g).mean r=f.mean r+g.mean r := by
  change (∫ t in (0:ℝ)..T, f (r,t)+g (r,t))/T=_
  rw [intervalIntegral.integral_add ((f.trace_cont r).intervalIntegrable ..) ((g.trace_cont r).intervalIntegrable ..)]
  unfold mean
  ring
theorem dr_mul (f g : Loop T) (r t : ℝ) : (f.mul g).dr (r,t)=f.dr (r,t)*g (r,t)+f (r,t)*g.dr (r,t) :=
  (radial_der (f.mul g).smooth r t).unique ((radial_der f.smooth r t).mul (radial_der g.smooth r t))
end Loop

/-- A single actual periodic observable X supports the mean estimate. Its
coordinate equation is (K X)/k = A δ + H s + Xθ. -/
theorem closed_mean_balance {T : ℝ} (A H δ s X : Loop T) {r : ℝ}
    (row : ∀ t, A (r,t)*δ (r,t)+H (r,t)*s (r,t)+X.dt (r,t)=0) :
    A.mean r*δ.mean r=-((A.mul δ.proj).mean r+(H.mul s).mean r) := by
  have eqn : (fun t => A (r,t)*δ (r,t)+H (r,t)*s (r,t))=fun t => -X.dt (r,t) :=
    funext fun t => eq_neg_of_add_eq_zero_left (row t)
  have split : (fun t => A (r,t)*δ (r,t)) =
      fun t => A (r,t)*δ.proj (r,t)+A (r,t)*δ.mean r := by
    funext t
    change A (r,t)*δ (r,t)=A (r,t)*(δ (r,t)-δ.mean r)+A (r,t)*δ.mean r
    ring
  have m := congrArg (fun f : ℝ→ℝ => (∫ t in (0:ℝ)..T, f t)/T) eqn
  change (((A.mul δ).add (H.mul s)).mean r)=_ at m
  rw [Loop.mean_add] at m
  change (A.mul δ).mean r+(H.mul s).mean r=(∫ t in (0:ℝ)..T, -X.dt (r,t))/T at m
  rw [intervalIntegral.integral_neg,neg_div] at m
  change (A.mul δ).mean r+(H.mul s).mean r= -X.dt.mean r at m
  rw [X.dt_mean,neg_zero] at m
  have prod : (A.mul δ).mean r=(A.mul δ.proj).mean r+A.mean r*δ.mean r := by
    change (∫ t in (0:ℝ)..T, A (r,t)*δ (r,t))/T=_
    rw [split,intervalIntegral.integral_add (((A.trace_cont r).mul (δ.proj.trace_cont r)).intervalIntegrable ..)
      (((A.trace_cont r).mul continuous_const).intervalIntegrable ..),add_div,A.mean_mul_const]
    rfl
  linarith

theorem closed_mean_jet {T : ℝ} (pos : 0<T) (A H δ s X : Loop T) {I : Set ℝ} (op : IsOpen I)
    (row : ∀ r∈I, ∀ t, A (r,t)*δ (r,t)+H (r,t)*s (r,t)+X.dt (r,t)=0) {r : ℝ} (hr : r∈I) :
    A.mean r*δ.dr.mean r= -((A.mul δ.proj).dr.mean r+(H.mul s).dr.mean r)-A.dr.mean r*δ.mean r := by
  have near : (fun r => A.mean r*δ.mean r) =ᶠ[𝓝 r]
      fun r => -((A.mul δ.proj).mean r+(H.mul s).mean r) := by
    filter_upwards [op.mem_nhds hr] with x hx using closed_mean_balance A H δ s X (row x hx)
  have eq := ((A.mean_der pos r).mul (δ.mean_der pos r)).unique
    ((((A.mul δ.proj).mean_der pos r).add ((H.mul s).mean_der pos r)).neg.congr_of_eventuallyEq near)
  linarith

/-- Physical position of this circle is given by c.x. Neighboring pressure
labels supply the third derivative via a genuine real parameter. All the
following relations are values of vectors or differentials and contain
no projected mean or transport estimate. -/
structure MeanFrame {T : ℝ} {d : Data T} {I : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar}
    {P : ℝ→ℝ} {axis origin : V} (c : Chart d I Ω B u p ψ P axis origin) where
  X : Scalar
  observable : Loop T
  A : Loop T
  H : Loop T
  k : ℝ×ℝ→ℝ
  bθ : Loop T
  x3 : ℝ→ℝ×ℝ→V
  slice_eq : x3 c.label=c.x
  smoothL : ∀ q : ℝ×ℝ, q.1∈I → DifferentiableAt ℝ (fun l => x3 l q) c.label
  kn : ∀ q : ℝ×ℝ, q.1∈I → k q ≠ 0
  diffX : ∀ q : ℝ×ℝ, q.1∈I → DifferentiableAt ℝ X (c.x q)
  invariant : ∀ q : ℝ×ℝ, q.1∈I → act (K axis origin) X (c.x q)=0
  trace : ∀ q : ℝ×ℝ, q.1∈I → observable q=X (c.x q)
  rotation : ∀ q : ℝ×ℝ, q.1∈I → K axis origin (c.x q)=
    d.delta q • fderiv ℝ c.x q (1,0) + d.s q • deriv (fun l => x3 l q) c.label +
      k q • fderiv ℝ c.x q (0,1)
  radialX : ∀ q : ℝ×ℝ, q.1∈I → fderiv ℝ X (c.x q) (fderiv ℝ c.x q (1,0))=k q*A q
  pressureX : ∀ q : ℝ×ℝ, q.1∈I → fderiv ℝ X (c.x q) (deriv (fun l => x3 l q) c.label)=k q*H q
  field : ∀ q : ℝ×ℝ, q.1∈I → B (c.x q)=
    c.g q.1 • deriv (fun l => x3 l q) c.label + bθ q • fderiv ℝ c.x q (0,1)

namespace MeanFrame
variable {T : ℝ} {d : Data T} {I : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar}
  {P : ℝ→ℝ} {axis origin : V} {c : Chart d I Ω B u p ψ P axis origin}
  (m : MeanFrame c)

private theorem pull_diff {f : Scalar} {j : Loop T} {q : ℝ×ℝ} (op : IsOpen I) (hq : q.1∈I)
    (df : DifferentiableAt ℝ f (c.x q)) (tr : ∀ z : ℝ×ℝ, z.1∈I → j z=f (c.x z)) :
    fderiv ℝ f (c.x q) (fderiv ℝ c.x q (0,1))=j.dt q := by
  have eqn : j.val =ᶠ[𝓝 q] (f ∘ c.x) :=
    ((continuous_fst.continuousAt (x:=q)).eventually (op.mem_nhds hq)).mono fun z hz => tr z hz
  change _=fderiv ℝ j.val q (0,1)
  rw [eqn.fderiv_eq,fderiv_comp q df (c.smoothAt q hq)]
  rfl

theorem true_rotation_row (op : IsOpen I) {r : ℝ} (hr : r∈I) (t : ℝ) :
    m.A (r,t)*d.delta (r,t)+m.H (r,t)*d.s (r,t)+m.observable.dt (r,t)=0 := by
  let q : ℝ×ℝ := (r,t)
  have hz := m.invariant q hr
  unfold act at hz
  rw [m.rotation q hr,map_add,map_add,map_smul,map_smul,map_smul,
    m.radialX q hr,m.pressureX q hr,pull_diff (c:=c) op hr (m.diffX q hr) m.trace] at hz
  simp only [smul_eq_mul] at hz
  apply (mul_eq_zero.mp (show m.k q*(m.A q*d.delta q+m.H q*d.s q+m.observable.dt q)=0 by linear_combination hz)).resolve_left (m.kn q hr)

theorem recovered_mean (pos : 0<T) (op : IsOpen I) {r : ℝ} (hr : r∈I) (nz : m.A.mean r≠0) :
    d.delta.mean r= -((m.A.mul d.delta.proj).mean r+(m.H.mul d.s).mean r)/m.A.mean r ∧
    d.delta.dr.mean r=(-((m.A.mul d.delta.proj).dr.mean r+(m.H.mul d.s).dr.mean r)-
      m.A.dr.mean r*d.delta.mean r)/m.A.mean r := by
  constructor
  · apply (eq_div_iff nz).mpr
    rw [mul_comm]
    exact closed_mean_balance m.A m.H d.delta d.s m.observable (m.true_rotation_row op hr)
  · apply (eq_div_iff nz).mpr
    rw [mul_comm]
    exact closed_mean_jet pos m.A m.H d.delta d.s m.observable op
      (fun _ h => m.true_rotation_row op h) hr

def dL (q : ℝ×ℝ) := deriv (fun l => act (K axis origin) ψ (m.x3 l q)) c.label

theorem true_pressure_derivative (op : IsOpen I) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {r : ℝ} (hr : r∈I) (t : ℝ) :
    m.dL (r,t)=(-(corrected (K axis origin) B p (c.x (r,t)) ⬝ᵥ grad ψ (c.x (r,t)))-
      m.bθ (r,t)*d.delta.dt (r,t))/c.g r := by
  let q : ℝ×ℝ := (r,t)
  let δ := act (K axis origin) ψ
  have reg := c.regular q hr
  have dψ := smoothAt_of_near qs.flux.smoothFlux (subset_closure reg.self_of_nhds.mem)
  have dδ := act_diff (rot_deriv axis origin (c.x q)).differentiableAt (dψ.of_le (m:=2) (by norm_cast))
  have g := (tokamak_regular_div_curl_transport ho he qs reg axis origin).1
  change fderiv ℝ δ (c.x q) (B (c.x q)) = _ at g
  rw [m.field q hr,map_add,map_smul,map_smul,pull_diff (c:=c) op hr dδ c.deltaTrace] at g
  have dδ3 : DifferentiableAt ℝ δ (m.x3 c.label q) := m.slice_eq.symm ▸ dδ
  have jet := dδ3.hasFDerivAt.comp_hasDerivAt c.label (m.smoothL q hr).hasDerivAt
  have j : m.dL q=fderiv ℝ δ (c.x q) (deriv (fun l => m.x3 l q) c.label) := by
    change deriv (fun l => δ (m.x3 l q)) c.label=_
    rw [← m.slice_eq]
    exact jet.deriv
  apply (eq_div_iff (c.gn r hr)).mpr
  change m.dL q*c.g q.1=_
  rw [j]
  simp only [smul_eq_mul] at g
  linear_combination g

end MeanFrame
end QSR.ProjectedTransport
