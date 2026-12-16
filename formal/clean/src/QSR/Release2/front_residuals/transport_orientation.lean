import QSR.Release2.front_coupling.projected_cutoff

/-! Flux reflection on a full physical loop supplies the opposite sign of the phase slope. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.CircleEnergy MeasureTheory Set Function
open scoped Topology Interval ContDiff

theorem periodic_either {L R T τ q : ℝ} (lr : L≤R) (hp : 0<T) (ht : 0<τ) (hq : 0<q)
    {v vr E z zθ : Cylinder} {C a : ℝ→ℝ}
    (cv : Continuous v) (cr : Continuous vr) (ce : Continuous E)
    (dv : ∀ r t, HasDerivAt (fun s => v (s,t)) (vr (r,t)) r)
    (dz : ∀ r t, HasDerivAt (fun θ => z (r,θ)) (zθ (r,t)) t)
    (per : ∀ r, Function.Periodic (fun t => z (r,t)) T)
    (vel : ∀ r∈Icc L R, ∀ t, v (r,t)= -C r*z (r,t))
    (source : ∀ r∈Icc L R, ∀ t, vr (r,t)-E (r,t)=a r*zθ (r,t))
    {φ δ : ℝ→ℝ} (dφ : ∀ r, HasDerivAt φ (δ r) r) (cδ : Continuous δ)
    (slope : (∀ r∈Icc L R, δ r≤ -q) ∨ (∀ r∈Icc L R, q≤δ r))
    (left : ∀ t, v (L,t)=0) (right : ∀ t, v (R,t)=0) :
    (τ*q)^2*(∫ r in L..R, weight τ φ r*pair T v v r) ≤
      ∫ r in L..R, weight τ φ r*pair T E E r := by
  rcases slope with fall|rise
  · exact periodic_weighted_transport lr hp ht hq cv cr ce dv dz per vel source dφ cδ fall left right
  let flip := fun z : ℝ×ℝ => (-z.1,z.2)
  have cf : Continuous flip := continuous_fst.neg.prodMk continuous_snd
  have inside (s : ℝ) (hs : s∈Icc (-R) (-L)) : -s∈Icc L R := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have h := periodic_weighted_transport (L:= -R) (R:= -L) (neg_le_neg lr) hp ht hq
    (v:=v ∘ flip) (vr:=fun z => -vr (flip z)) (E:=fun z => -E (flip z))
    (z:=z ∘ flip) (zθ:=zθ ∘ flip) (C:=fun s => C (-s)) (a:=fun s => -a (-s))
    (cv.comp cf) (cr.comp cf).neg (ce.comp cf).neg
    (fun r t => by simpa [flip] using (dv (-r) t).comp r (hasDerivAt_id r).neg)
    (fun r t => dz (-r) t) (fun r => per (-r)) (fun r hr => vel (-r) (inside r hr))
    (fun r hr t => by dsimp [flip]; linarith only [source (-r) (inside r hr) t])
    (φ:=fun r => φ (-r)) (δ:=fun r => -δ (-r))
    (fun r => by simpa using (dφ (-r)).comp r (hasDerivAt_id r).neg)
    (cδ.comp continuous_neg).neg (fun r hr => neg_le_neg (rise (-r) (inside r hr)))
    (fun t => by simpa [flip] using right t) (fun t => by simpa [flip] using left t)
  have cvt (r : ℝ) : pair T (v ∘ flip) (v ∘ flip) r=pair T v v (-r) := rfl
  have cet (r : ℝ) : pair T (fun x => -E (flip x)) (fun x => -E (flip x)) r=pair T E E (-r) := by
    simp [pair,flip]
  simp_rw [cvt,cet] at h
  change (τ*q)^2*(∫ r in -R..-L,(fun s => weight τ φ s*pair T v v s) (-r))≤
    ∫ r in -R..-L,(fun s => weight τ φ s*pair T E E s) (-r) at h
  rw [intervalIntegral.integral_comp_neg (f:=fun s => weight τ φ s*pair T v v s),
    intervalIntegral.integral_comp_neg (f:=fun s => weight τ φ s*pair T E E s)] at h
  simpa only [neg_neg] using h

#print axioms periodic_either
end QSR.FrontResidual

namespace QSR.ProjectedTransport.Chart
open QSR.Target QSR.LocalJet QSR.CircleEnergy Set Filter MeasureTheory
open scoped ContDiff Topology
open private radial_der radial_smooth angle_der from QSR.Release2.circle_front_linear.circle_energy
open private periodic_radial from QSR.Release2.circle_front_linear.full_circle
variable {T : ℝ} {d : Data T} {I : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar}
  {P : ℝ→ℝ} {axis origin : V} (c : Chart d I Ω B u p ψ P axis origin)
include c
theorem field_to_either_estimate (hp : 0<T) (op : IsOpen I) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {L R τ k : ℝ} (lr : L≤R)
    (cover : Icc L R ⊆ I) (ht : 0<τ) (hk : 0<k) {φ D χ : ℝ→ℝ}
    (dφ : ∀ r, HasDerivAt φ (D r) r) (cD : Continuous D) (slope : (∀ r∈Icc L R, D r≤ -k) ∨ (∀ r∈Icc L R, k≤D r))
    (cut : ContDiff ℝ ∞ χ) (left : χ L=0) (right : χ R=0) :
    let v := FullCircle.velocity T d.a d.C (d.n hp).val (d.F hp).val
    let E := FullCircle.forcing d.a v (d.F hp).val
    let f := fun z : ℝ×ℝ => χ z.1*v z
    let S := fun z : ℝ×ℝ => χ z.1*E z+deriv χ z.1*v z
    (τ*k)^2*(∫ r in L..R, weight τ φ r*pair T f f r) ≤ ∫ r in L..R, weight τ φ r*pair T S S r := by
  intro v E f S
  let w := FullCircle.amplitude T d.a d.C (d.n hp).val (d.F hp).val
  obtain ⟨sw,sv,sE,per,eqs⟩ := FullCircle.lifted_equations hp op d.sa d.sc (d.n hp).smooth (d.F hp).smooth d.an
    (d.n hp).period (d.F hp).period (fun r _ => (d.both_zero_mean hp).1 r)
    (fun r _ => (d.both_zero_mean hp).2 r) (fun _ hr => c.field_to_transport hp op ho he qs hr)
  let v₁ := fun z : ℝ×ℝ => deriv χ z.1*v z+χ z.1*radial v z
  let z := fun q : ℝ×ℝ => χ q.1*radial w q
  let z₁ := fun q : ℝ×ℝ => χ q.1*angle (radial w) q
  have dc := (contDiff_infty_iff_deriv.mp cut).2.continuous
  have χc : Continuous (fun p : ℝ×ℝ => χ p.1) := cut.continuous.comp continuous_fst
  have dχc : Continuous (fun p : ℝ×ℝ => deriv χ p.1) := dc.comp continuous_fst
  have cf : Continuous f := χc.mul sv.continuous
  have cd : Continuous v₁ := (dχc.mul sv.continuous).add (χc.mul (radial_smooth sv).continuous)
  have cs : Continuous S := (χc.mul sE.continuous).add (dχc.mul sv.continuous)
  apply QSR.FrontResidual.periodic_either (v:=f) (vr:=v₁) (E:=S) (z:=z) (zθ:=z₁) (C:=d.C) (a:=d.a)
    lr hp ht hk cf cd cs _ _ _ _ _ dφ cD slope (by intro t; simp [f,left]) (by intro t; simp [f,right])
  · intro r t
    exact ((cut.differentiable (by simp) r).hasDerivAt.mul (radial_der sv r t))
  · intro r t
    exact (angle_der (radial_smooth sw) r t).const_mul (χ r)
  · intro r t
    exact congrArg (fun x => χ r*x) (periodic_radial sw per r t)
  · intro r hr t
    change χ r*v (r,t) = -d.C r*(χ r*radial w (r,t))
    have e : v (r,t)= -d.C r*radial w (r,t) := (eqs r (cover hr) t).2.2.1
    rw [e]; ring
  · intro r hr t
    have e : radial v (r,t)-E (r,t)=d.a r*angle (radial w) (r,t) := (eqs r (cover hr) t).2.2.2
    dsimp only [v₁,S,z₁,Prod.fst]
    linear_combination χ r*e
#print axioms field_to_either_estimate
end QSR.ProjectedTransport.Chart
