import QSR.Release2.front_residuals.transport_orientation
import QSR.Release2.front_residuals.transport_source

/-! A single compact family controls the two orientations of the weighted transport residual. -/
noncomputable section
namespace QSR.FrontInvariant.PhysicalFamily
open QSR.Target QSR.LocalJet QSR.FrontCoordinates QSR.FrontPeriodic QSR.ProjectedTransport
open QSR.FrontGreen QSR.CircleEnergy QSR.FrontResidual QSR.RotationVariation
open Set MeasureTheory Function Filter
open scoped ContDiff Interval Topology
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

/-- One constant for all pressure labels, both possible orientations, all cutoffs with both
zero endpoints and all positive exponents. No lower bound on the multiplier C is assumed. -/
theorem weighted_transport_residual (f : PhysicalFamily ch a o) (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {S : Set ℝ} (sc : IsCompact S) (sl : S⊆around (totalPressure p B y) (f.b/2))
    {L R : ℝ} (lr : L≤R) (band : Icc L R⊆around (ψ y) (f.b/2)) :
    ∃ K≥0, ∀ l∈S, ∀ {τ k : ℝ}, 0<τ → 0<k → ∀ {φ D χ : ℝ→ℝ},
      (∀ s,HasDerivAt φ (D s) s) → Continuous D →
      ((∀ s∈Icc L R,D s≤ -k) ∨ (∀ s∈Icc L R,k≤D s)) →
      ContDiff ℝ ∞ χ → χ L=0 → χ R=0 →
      let v := ((f.data l).vel zero_lt_one).val
      let U := fun i => (f.cartesianU dom eq qs l i).val
      (τ*k)^2*(∫ s in L..R,weight τ φ s*(χ s^2*energy 1 v s))≤
        K*∫ s in L..R,weight τ φ s*(χ s^2*(energy 1 v s+secondEnergy 1 U s)+deriv χ s^2*energy 1 v s) := by
  obtain ⟨M,m,N,n,_,_,jet⟩ := f.compact_physical_estimates dom eq qs sc sl band
  let ratio (z : ℝ×ℝ) := deriv (f.data z.1).a z.2/(f.data z.1).a z.2
  have cratio : Continuous ratio :=
    (joint_scalar_deriv f.joint.a).continuous.div f.joint.a.continuous (fun z => (f.data z.1).an z.2)
  obtain ⟨A,ab⟩ := (sc.prod (isCompact_Icc (a:=L) (b:=R))).exists_bound_of_continuousOn cratio.continuousOn
  let K := 4*(1+A^2+A^2*M+N)
  have kp : 0≤K := by dsimp [K];positivity
  refine ⟨K,kp,?_⟩
  intro l hl τ k ht hk φ D χ dφ cd slope cut left right
  let d := f.data l
  let v := (d.vel zero_lt_one).val
  let ff := d.F zero_lt_one
  let U := f.cartesianU dom eq qs l
  let rhs := fun z : ℝ×ℝ => χ z.1*(FullCircle.forcing d.a v ff.val z)+deriv χ z.1*v z
  let Z := fun s => χ s^2*(energy 1 v s+secondEnergy 1 (fun i => (U i).val) s)+deriv χ s^2*energy 1 v s
  have pc : Continuous φ := continuous_iff_continuousAt.mpr fun s => (dφ s).continuousAt
  have wc : Continuous (weight τ φ) := (continuous_const.mul pc).rexp
  have cv : Continuous v := (d.vel zero_lt_one).smooth.continuous
  have dc := (contDiff_infty_iff_deriv.mp cut).2.continuous
  have cz : Continuous Z := ((cut.continuous.pow 2).mul ((energy_cont cv).add (second_cont U))).add
    ((dc.pow 2).mul (energy_cont cv))
  have ar : Continuous (fun z : ℝ×ℝ => deriv d.a z.1/d.a z.1) :=
    (((contDiff_infty_iff_deriv.mp d.sa).2.continuous.div d.sa.continuous d.an).comp continuous_fst)
  have ce : Continuous (FullCircle.forcing d.a v ff.val) := (ar.mul (cv.add ff.smooth.continuous)).sub ff.dr.smooth.continuous
  have cs : Continuous rhs := ((cut.continuous.comp continuous_fst).mul ce).add ((dc.comp continuous_fst).mul cv)
  have point (s : ℝ) (hs : s∈Icc L R) : energy 1 rhs s≤K*Z s := by
    have rat : (ratio (l,s))^2≤A^2 := sq_le_sq.mpr ((ab (l,s) ⟨hl,hs⟩).trans (le_abs_self A))
    have j := jet l hl s hs
    have ub := j.1.trans (mul_le_mul_of_nonneg_left (first_le_second (fun i => (U i).val) s) m)
    apply (four_energy cv ff.smooth.continuous ff.dr.smooth.continuous (χ s) (deriv χ s) (ratio (l,s)) s).trans
    exact collect (sq_nonneg A) m n rat (energy_pos v s) (energy_pos ff.val s)
      (second_pos (fun i => (U i).val) s) ub j.2.1
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) lr
    ((wc.mul (energy_cont cs)).intervalIntegrable L R) ((wc.mul (continuous_const (y:=K) |>.mul cz)).intervalIntegrable L R)
    (fun s hs => mul_le_mul_of_nonneg_left (point s hs) (Real.exp_pos _).le)
  have pull : (∫ s in L..R, weight τ φ s*(K*Z s))=K*∫ s in L..R, weight τ φ s*Z s := by
    simp_rw [show ∀ s, weight τ φ s*(K*Z s)=K*(weight τ φ s*Z s) by intro s; ring,intervalIntegral.integral_const_mul]
  rw [pull] at cmp
  have half := (half_lt_self f.bp).le
  obtain ⟨c,_⟩ := f.charts l (around_mono _ half (sl hl))
  have first := c.field_to_either_estimate zero_lt_one isOpen_Ioo dom eq qs lr (band.trans (around_mono _ half))
    ht hk dφ cd slope cut left right
  change (τ*k)^2*(∫ s in L..R,weight τ φ s*pair 1 (fun z => χ z.1*v z) (fun z => χ z.1*v z) s)≤
    ∫ s in L..R,weight τ φ s*pair 1 rhs rhs s at first
  have epr (s : ℝ) : pair 1 rhs rhs s=energy 1 rhs s := by simp [pair,energy,pow_two]
  simp_rw [energy_scale,epr] at first
  exact first.trans cmp

#print axioms weighted_transport_residual
end QSR.FrontInvariant.PhysicalFamily
