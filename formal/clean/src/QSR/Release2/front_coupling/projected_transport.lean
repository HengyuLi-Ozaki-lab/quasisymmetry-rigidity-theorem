import QSR.Release2.front_coupling.projected_calculus
import QSR.TokamakRegularInterface

/-! Angular projection of the original transverse-variation equation.  All
coefficients inside the physical source products retain their angular
dependence. A smooth periodic extension in the radial coordinate makes the
previous global definitions of the inverse applicable; all field identities
are required only on the physical open radial band. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.CircleEnergy MeasureTheory Filter Function Set
open scoped ContDiff Topology
open private angle_der from QSR.Release2.circle_front_linear.circle_energy
set_option maxHeartbeats 900000

/-- Quantities restricted to one fixed total-pressure label.  On a physical chart
`innerU = U·u` and `transverseU = U(T)/B(T)` are unrestricted angular functions. -/
structure Data (T : ℝ) where
  a : ℝ→ℝ
  C : ℝ→ℝ
  b : ℝ→ℝ
  sa : ContDiff ℝ ∞ a
  sc : ContDiff ℝ ∞ C
  sb : ContDiff ℝ ∞ b
  an : ∀ r, a r≠0
  delta : Loop T
  s : Loop T
  innerU : Loop T
  transverseU : Loop T

namespace Data
variable {T : ℝ} (d : Data T)
def bs := Loop.scale d.b d.sb d.s
def eta := d.delta.add d.bs
def H₀ := ((Loop.scale d.C d.sc d.transverseU).sub d.innerU).sub
  (Loop.scale (deriv d.C) (contDiff_infty_iff_deriv.mp d.sc).2 d.bs)
def A₀ := d.H₀.proj
def A₁ := d.bs.dr.proj
def G (ht : 0<T) := Loop.green ht d.a (fun r => deriv d.C r/d.a r) d.sa
  ((contDiff_infty_iff_deriv.mp d.sc).2.div d.sa d.an) d.an d.A₀
def n (ht : 0<T) := d.eta.proj.sub (d.G ht)
def F (ht : 0<T) := d.A₁.sub (d.G ht).dr

/-- Equation before adding `bs` and before subtracting a single circle mean.
It is regular at every zero of `C`. -/
def RawAt (r t : ℝ) : Prop :=
  d.C r*d.delta.dr (r,t)+d.a r*d.delta.dt (r,t)-deriv d.C r*d.delta (r,t) =
    -(d.a r*d.b r)*d.s.dt (r,t)-d.innerU (r,t)+d.C r*d.transverseU (r,t)

theorem eta_equation {r t : ℝ} (raw : d.RawAt r t) :
    d.C r*d.eta.dr (r,t)+d.a r*d.eta.dt (r,t)-deriv d.C r*d.eta (r,t)=
      d.H₀ (r,t)+d.C r*d.bs.dr (r,t) := by
  unfold RawAt at raw
  rw [eta,Loop.dr_add,Loop.dt_add, show d.bs.dt (r,t)=_ from Loop.dt_scale d.b d.sb d.s r t]
  change d.C r*(d.delta.dr (r,t)+d.bs.dr (r,t))+d.a r*(d.delta.dt (r,t)+d.b r*d.s.dt (r,t))-
    deriv d.C r*(d.delta (r,t)+d.bs (r,t))=
      (d.C r*d.transverseU (r,t)-d.innerU (r,t)-deriv d.C r*d.bs (r,t))+d.C r*d.bs.dr (r,t)
  linear_combination raw

/-- Projection of the unmodified products; differentiation and projection
commute with the radial derivative, and the angular derivative has zero mean. -/
theorem projected_eta_equation (ht : 0<T) {r : ℝ} (raw : ∀ z, d.RawAt r z) (t : ℝ) :
    d.C r*d.eta.proj.dr (r,t)+d.a r*d.eta.proj.dt (r,t)-deriv d.C r*d.eta.proj (r,t)=
      d.A₀ (r,t)+d.C r*d.A₁ (r,t) := by
  let er := fun z => d.eta.dr (r,z)
  let eθ := fun z => d.eta.dt (r,z)
  let e := fun z => d.eta (r,z)
  let H := fun z => d.H₀ (r,z)
  let A := fun z => d.bs.dr (r,z)
  have cr : Continuous er := d.eta.dr.trace_cont r
  have ct : Continuous eθ := d.eta.dt.trace_cont r
  have ce : Continuous e := d.eta.trace_cont r
  have ch : Continuous H := d.H₀.trace_cont r
  have ca : Continuous A := d.bs.dr.trace_cont r
  have eqn : (fun z => d.C r*er z+d.a r*eθ z-deriv d.C r*e z)=
      (fun z => H z+d.C r*A z) := funext fun z => d.eta_equation (raw z)
  have pr := congrArg (fun f => Loop.fiberProj T f t) eqn
  dsimp only at pr
  rw [Loop.fiberProj_sub _ _ ((continuous_const.mul cr).add (continuous_const.mul ct)) (continuous_const.mul ce),
    Loop.fiberProj_add _ _ (continuous_const.mul cr) (continuous_const.mul ct),Loop.fiberProj_add _ _ ch (continuous_const.mul ca),
    Loop.fiberProj_scale,Loop.fiberProj_scale,Loop.fiberProj_scale,Loop.fiberProj_scale] at pr
  change d.C r*Loop.fiberProj T (fun z => d.eta.dr (r,z)) t +
    d.a r*Loop.fiberProj T (fun z => d.eta.dt (r,z)) t -
    deriv d.C r*d.eta.proj (r,t) = d.A₀ (r,t)+d.C r*d.A₁ (r,t) at pr
  rwa [Loop.fiberProj_dr ht,Loop.fiberProj_dt] at pr

theorem green_equation (ht : 0<T) (r t : ℝ) :
    d.a r*(d.G ht).dt (r,t)-deriv d.C r*d.G ht (r,t)=d.A₀ (r,t) := by
  have h := CircleInverse.angular_right_inverse (a:=d.a r) (b:=deriv d.C r/d.a r) ht (d.an r)
    (g:=fun z => d.A₀ (r,z)) (d.A₀.smooth.comp (contDiff_const.prodMk contDiff_id))
    (d.A₀.period r) (d.H₀.proj_zero_integral ht r) t
  have q := (angle_der (d.G ht).smooth r t).deriv
  change deriv (CircleInverse.recover T (d.a r) (deriv d.C r/d.a r) (fun z => d.A₀ (r,z))) t =
    (d.G ht).dt (r,t) at q
  rw [q,mul_div_cancel₀ _ (d.an r)] at h
  exact h

/-- Physical transport for `n=Pη-G A₀` and `F=A₁-∂r(G A₀)`, including
complete zero intervals of the toroidal profile. -/
theorem projected_transport (ht : 0<T) {r : ℝ} (raw : ∀ z, d.RawAt r z) (t : ℝ) :
    d.C r*radial (d.n ht).val (r,t)+d.a r*angle (d.n ht).val (r,t)-
      deriv d.C r*d.n ht (r,t)=d.C r*d.F ht (r,t) := by
  change d.C r*(d.n ht).dr (r,t)+d.a r*(d.n ht).dt (r,t)-
    deriv d.C r*d.n ht (r,t)=d.C r*d.F ht (r,t)
  rw [n,Loop.dr_sub,Loop.dt_sub]
  change d.C r*(d.eta.proj.dr (r,t)-(d.G ht).dr (r,t))+
    d.a r*(d.eta.proj.dt (r,t)-(d.G ht).dt (r,t))-
    deriv d.C r*(d.eta.proj (r,t)-d.G ht (r,t)) = d.C r*(d.A₁ (r,t)-(d.G ht).dr (r,t))
  linear_combination d.projected_eta_equation ht raw t - d.green_equation ht r t

theorem both_zero_mean (ht : 0<T) : (d.n ht).ZeroIntegral ∧ (d.F ht).ZeroIntegral := by
  have zeroG : (d.G ht).ZeroIntegral := fun r =>
    Loop.green_zero_integral ht _ _ _ _ _ _ r (d.H₀.proj_zero_integral ht r)
  exact ⟨Loop.zeroIntegral_sub (d.eta.proj_zero_integral ht) zeroG,
    Loop.zeroIntegral_sub (d.bs.dr.proj_zero_integral ht) (Loop.zeroIntegral_dr ht zeroG)⟩

/-- Downstream consumer of the actual all-angle reconstruction. -/
theorem raw_lift (ht : 0<T) {I : Set ℝ} (op : IsOpen I) (raw : ∀ r∈I, ∀ t, d.RawAt r t) :
    let n := (d.n ht).val
    let F := (d.F ht).val
    let w := FullCircle.amplitude T d.a d.C n F
    let v := FullCircle.velocity T d.a d.C n F
    ∀ r∈I, ∀ t, n (r,t)=d.C r*w (r,t) ∧ radial n (r,t)=deriv d.C r*w (r,t)-v (r,t) ∧
      v (r,t)= -d.C r*radial w (r,t) ∧
      radial v (r,t)-FullCircle.forcing d.a v F (r,t)=d.a r*angle (radial w) (r,t) := by
  exact (FullCircle.lifted_equations ht op d.sa d.sc (d.n ht).smooth (d.F ht).smooth d.an
    (d.n ht).period (d.F ht).period (fun r _ => (d.both_zero_mean ht).1 r)
    (fun r _ => (d.both_zero_mean ht).2 r) (fun r hr => d.projected_transport ht (raw r hr))).2.2.2.2

end Data

open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Matrix
open private act_diff rot_deriv strength_smooth from QSR.RotationVariation

/-- A fixed-l slice of a periodic label chart. The coordinate inputs are pointwise
trace values, the direction of the real generator, and the angular coefficient
of the real vector Z. The radial coefficient of Z is deliberately unspecified:
the physical transverse identity and dψ on this chart will determine it. -/
structure Chart {T : ℝ} (d : Data T) (I : Set ℝ) (Ω : Set V) (B u : Field) (p ψ : Scalar)
    (P : ℝ→ℝ) (axis origin : V) where
  x : ℝ×ℝ→V
  smoothAt : ∀ q : ℝ×ℝ, q.1∈I → DifferentiableAt ℝ x q
  period : ∀ r∈I, Periodic (fun t => x (r,t)) T
  label : ℝ
  g : ℝ→ℝ
  ν : ℝ→ℝ
  gn : ∀ r∈I, g r≠0
  regular : ∀ q : ℝ×ℝ, q.1∈I →
    ∀ᶠ y in 𝓝 (x q), TokamakRegularProfileAt Ω B u p ψ P d.C y
  flux : ∀ q : ℝ×ℝ, q.1∈I → ψ (x q)=q.1
  pressure : ∀ q : ℝ×ℝ, q.1∈I → totalPressure p B (x q)=label
  magneticSpeed : ∀ q : ℝ×ℝ, q.1∈I → act B (totalPressure p B) (x q)=g q.1
  generator : ∀ q : ℝ×ℝ, q.1∈I → u (x q)=ν q.1 • fderiv ℝ x q (0,1)
  angularZ : ∀ q : ℝ×ℝ, q.1∈I → ∃ k : ℝ, B (x q) ×₃ grad (totalPressure p B) (x q)=
    k • fderiv ℝ x q (1,0) + (-(d.a q.1*g q.1)) • fderiv ℝ x q (0,1)
  bCoefficient : ∀ r∈I, -(d.a r*g r)*d.b r=(label-2*P r)*ν r
  deltaTrace : ∀ q : ℝ×ℝ, q.1∈I → d.delta q=act (K axis origin) ψ (x q)
  sTrace : ∀ q : ℝ×ℝ, q.1∈I → d.s q=act (K axis origin) (totalPressure p B) (x q)
  innerTrace : ∀ q : ℝ×ℝ, q.1∈I → d.innerU q=corrected (K axis origin) B p (x q) ⬝ᵥ u (x q)
  transverseTrace : ∀ q : ℝ×ℝ, q.1∈I → d.transverseU q=
    act (corrected (K axis origin) B p) (totalPressure p B) (x q)/g q.1

namespace Chart
variable {T : ℝ} {d : Data T} {I : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar}
  {P : ℝ→ℝ} {axis origin : V}
variable (c : Chart d I Ω B u p ψ P axis origin)

private theorem pulled_deriv {f : Scalar} {j : Cylinder} {q : ℝ×ℝ} (op : IsOpen I)
    (hq : q.1∈I) (df : DifferentiableAt ℝ f (c.x q))
    (matchJ : ∀ p : ℝ×ℝ, p.1∈I → j p=f (c.x p)) (v : ℝ×ℝ) :
    fderiv ℝ f (c.x q) (fderiv ℝ c.x q v) = fderiv ℝ j q v := by
  have eqn : j =ᶠ[𝓝 q] (f ∘ c.x) :=
    ((continuous_fst.continuousAt (x:=q)).eventually (op.mem_nhds hq)).mono fun z hz => matchJ z hz
  rw [eqn.fderiv_eq,fderiv_comp q df (c.smoothAt q hq)]
  rfl

/-- Fourier-free physical starting point, obtained from the Revision 4 fields.
It yields the unprojected equation and the pointwise identification
`s=2B·U` needed to estimate the eventual source from U. -/
theorem raw_and_s (op : IsOpen I) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) {r : ℝ} (hr : r∈I) (θ : ℝ) :
    d.RawAt r θ ∧ d.s (r,θ)=2*(B (c.x (r,θ)) ⬝ᵥ corrected (K axis origin) B p (c.x (r,θ))) := by
  let q : ℝ×ℝ := (r,θ)
  let l := totalPressure p B
  let X := K axis origin
  let U := corrected X B p
  let δ := act X ψ
  let s := act X l
  let z := B (c.x q) ×₃ grad l (c.x q)
  have reg := c.regular q hr
  have obs := reg.self_of_nhds
  have mem := subset_closure obs.mem
  have db := smoothAt_of_near he.smoothB mem
  have dp := smoothAt_of_near he.smoothP mem
  have dψ := smoothAt_of_near hq.flux.smoothFlux mem
  have dT : ContDiffAt ℝ 2 l (c.x q) :=
    ((contDiffAt_const (c:=(2:ℝ))).mul (dp.of_le (by norm_cast))).add (strength_smooth (db.of_le (by norm_cast)))
  have dX := (rot_deriv axis origin (c.x q)).differentiableAt
  have pδ := c.pulled_deriv op hr (act_diff dX (dψ.of_le (m:=2) (by norm_cast))) c.deltaTrace
  have ps := c.pulled_deriv op hr (act_diff dX dT) c.sTrace
  have pf := c.pulled_deriv (j:=Prod.fst) op hr (dψ.differentiableAt (by simp)) (fun t h => (c.flux t h).symm)
  have pfR := pf (1,0)
  have pfθ := pf (0,1)
  rw [fderiv_fst] at pfR pfθ
  change _=1 at pfR
  change _=0 at pfθ
  obtain ⟨k,frame⟩ := c.angularZ q hr
  have zz := tokamak_regular_transverse_transport ho he hq reg axis origin
  change fderiv ℝ ψ (c.x q) z= -d.C (ψ (c.x q))*act B l (c.x q) ∧
    s (c.x q)=2*(B (c.x q) ⬝ᵥ U (c.x q)) ∧
    fderiv ℝ δ (c.x q) z= -strength B (c.x q)*fderiv ℝ s (c.x q) (u (c.x q))+
      act B l (c.x q)*(U (c.x q) ⬝ᵥ u (c.x q))-d.C (ψ (c.x q))*act U l (c.x q)-
        deriv d.C (ψ (c.x q))*act B l (c.x q)*δ (c.x q) at zz
  change z= k • _ + _ at frame
  obtain ⟨zf,sU,zd⟩ := zz
  rw [c.flux q hr,c.magneticSpeed q hr,frame,map_add,map_smul,map_smul,pfR,pfθ] at zf
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero] at zf
  have h : strength B (c.x q)=c.label-2*P r := by
    have h₁ := c.pressure q hr
    have h₂ := obs.pressure
    rw [c.flux q hr] at h₂
    change 2*p (c.x q)+strength B (c.x q)=c.label at h₁
    change p (c.x q)=P r at h₂
    linarith
  rw [frame,map_add,map_smul,map_smul,zf, c.generator q hr,map_smul,
    c.flux q hr,c.magneticSpeed q hr,h] at zd
  refine ⟨?_,(c.sTrace q hr).trans sU⟩
  change d.C r*d.delta.dr q+d.a r*d.delta.dt q-deriv d.C r*d.delta q =
    -(d.a r*d.b r)*d.s.dt q-d.innerU q+d.C r*d.transverseU q
  rw [c.innerTrace q hr,c.transverseTrace q hr,c.deltaTrace q hr,c.generator q hr]
  have a₁ : fderiv ℝ δ (c.x q) (fderiv ℝ c.x q (1,0))=d.delta.dr q := pδ (1,0)
  have a₂ : fderiv ℝ δ (c.x q) (fderiv ℝ c.x q (0,1))=d.delta.dt q := pδ (0,1)
  have a₃ : fderiv ℝ s (c.x q) (fderiv ℝ c.x q (0,1))=d.s.dt q := ps (0,1)
  rw [a₁,a₂,a₃] at zd
  simp only [smul_eq_mul, q, Prod.fst] at zd ⊢
  have coeff := c.bCoefficient r hr
  field_simp [c.gn r hr]
  dsimp only [q, l, X, U, δ] at zd
  simp only [dotProduct_smul,smul_eq_mul] at zd
  linear_combination -zd - (d.s.dt (r,θ)) * coeff

/-- The two raw scalar source blocks in the actual Euclidean field U, before
circle projection. Their factors U·u, B·U and U(T) may vary along a circle. -/
theorem physical_source_blocks (op : IsOpen I) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) {r : ℝ} (hr : r∈I) (θ : ℝ) :
    let y := c.x (r,θ)
    let U := corrected (K axis origin) B p
    let l := totalPressure p B
    d.bs (r,θ)=2*d.b r*(B y ⬝ᵥ U y) ∧
    d.H₀ (r,θ)=d.C r*(act U l y/c.g r)-(U y ⬝ᵥ u y)-
      deriv d.C r*(2*d.b r*(B y ⬝ᵥ U y)) := by
  dsimp only
  have src := (c.raw_and_s op ho he hq hr θ).2
  have bs : d.bs (r,θ)=2*d.b r*(B (c.x (r,θ)) ⬝ᵥ corrected (K axis origin) B p (c.x (r,θ))) := by
    change d.b r*d.s (r,θ)=_
    rw [src]
    ring
  refine ⟨bs,?_⟩
  change d.C r*d.transverseU (r,θ)-d.innerU (r,θ)-deriv d.C r*d.bs (r,θ)=_
  rw [c.transverseTrace (r,θ) hr,c.innerTrace (r,θ) hr,bs]

include c

/-- From the original strong equations to the projected all-angle transport
identity, including the non-invertible radial profile. -/
theorem field_to_transport (ht : 0<T) (op : IsOpen I) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) {r : ℝ} (hr : r∈I) (t : ℝ) :
    d.C r*radial (d.n ht).val (r,t)+d.a r*angle (d.n ht).val (r,t)-
      deriv d.C r*d.n ht (r,t)=d.C r*d.F ht (r,t) :=
  d.projected_transport ht (fun z => (c.raw_and_s op ho he hq hr z).1) t

/-- The unchanged weighted full-circle theorem called on actual physical
source data. The endpoint conditions here concern the recovered velocity;
localization commutator estimates are a separate step. -/
theorem field_to_full_circle (ht : 0<T) (op : IsOpen I) (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) {L R τ k : ℝ} (lr : L≤R) (cover : Icc L R ⊆ I) (htau : 0<τ) (hk : 0<k)
    {φ D : ℝ→ℝ} (dφ : ∀ r, HasDerivAt φ (D r) r) (cD : Continuous D) (fall : ∀ r∈Icc L R, D r≤ -k)
    (left : ∀ t, FullCircle.velocity T d.a d.C (d.n ht).val (d.F ht).val (L,t)=0)
    (right : ∀ t, FullCircle.velocity T d.a d.C (d.n ht).val (d.F ht).val (R,t)=0) :
    let v := FullCircle.velocity T d.a d.C (d.n ht).val (d.F ht).val
    let E := FullCircle.forcing d.a v (d.F ht).val
    (τ*k)^2*(∫ r in L..R, weight τ φ r*pair T v v r) ≤ ∫ r in L..R, weight τ φ r*pair T E E r :=
  FullCircle.full_circle_weighted ht lr htau hk op cover d.sa d.sc (d.n ht).smooth (d.F ht).smooth
    d.an (d.n ht).period (d.F ht).period (fun r _ => (d.both_zero_mean ht).1 r)
    (fun r _ => (d.both_zero_mean ht).2 r) (fun _ hr => c.field_to_transport ht op ho he hq hr)
    dφ cD fall left right

end Chart

end QSR.ProjectedTransport
