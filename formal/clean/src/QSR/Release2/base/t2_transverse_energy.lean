import QSR.TokamakRegularInterface
import QSR.TokamakRellich

/-! Transverse transport at a first regular stopping surface. The tests need
only local coefficient regularity, and the divergence is the Euclidean one. -/
noncomputable section
namespace QSR.TokamakTransverseEnergy
open QSR.TokamakRellich QSR.LocalJet QSR.Target QSR.RotationVariation MeasureTheory Set Filter Matrix
open scoped Topology ContDiff
open private deriv_smooth from QSR.TokamakRegularInterface
open private integral_div_zero integrate_near_test div_smooth from QSR.TokamakRellich

/-- Coercivity for the conjugated transport operator Zf - m f on compact
tests. The estimate has gain q and allows variable divergence and potential. -/
theorem localized_transport_energy {Z : Field} {f m : Scalar} {q : ℝ}
    (fc : HasCompactSupport f) (sf : ContDiff ℝ ∞ f) (hq : 0≤q)
    (coeff : ∀ x∈tsupport f, ContDiffAt ℝ ∞ Z x ∧ ContinuousAt m x)
    (gain : ∀ x∈tsupport f, 2*q≤2*m x+div Z x) :
    q^2 * (∫ x, (f x)^2) ≤ ∫ x, (act Z f x-m x*f x)^2 := by
  classical
  let flux : Field := fun x => (f x)^2 • Z x
  let L : Scalar := fun x => act Z f x-m x*f x
  have off {x : V} (h : x∉tsupport f) : flux =ᶠ[𝓝 x] 0 ∧ L =ᶠ[𝓝 x] 0 := by
    have z := not_mem_tsupport_iff_eventuallyEq.mp h
    constructor
    · filter_upwards [z] with y hy
      simp [flux,hy]
    · filter_upwards [z,z.fderiv (𝕜 := ℝ)] with y hy hd
      simp [L,act,hy,hd]
  have sflux : ContDiff ℝ ∞ flux := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases h : x∈tsupport f
    · exact (sf.contDiffAt.pow 2).smul (coeff x h).1
    exact (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq (off h).1
  have cflux : HasCompactSupport flux := by
    apply HasCompactSupport.of_support_subset_isCompact fc
    intro x hx
    by_contra h
    exact hx (off h).1.self_of_nhds
  have il : Integrable (fun x => (L x)^2) := by
    apply integrate_near_test fc
    · intro x hx
      exact (((sf.fderiv_right (m := ∞) (by simp)).contDiffAt.clm_apply (coeff x hx).1).continuousAt.sub
        ((coeff x hx).2.mul sf.continuous.continuousAt)).pow 2
    · intro x hx
      filter_upwards [(off hx).2] with y hy
      simp [hy]
  have idiv : Integrable (div flux) := by
    apply integrate_near_test fc
    · exact fun x _ => (div_smooth sflux.contDiffAt).continuousAt
    · intro x hx
      filter_upwards [(off hx).1.fderiv (𝕜 := ℝ)] with y hy
      simp [div,fieldJet,Matrix.trace,Matrix.diag,hy]
  have f2 : Integrable (fun x => f x ^ 2) :=
    (sf.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using fc.mul_right (f' := f))
  have point (x : V) : q^2*(f x)^2 ≤ (L x)^2+q*div flux x := by
    by_cases hx : x∈tsupport f
    · have prod := QSR.VacuumRank.div_smul ((sf.contDiffAt.pow 2).differentiableAt (by simp))
          ((coeff x hx).1.differentiableAt (by simp))
      have derivSq := DFunLike.congr_fun (((sf.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt.mul
        ((sf.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt).fderiv (Z x)
      have de : div flux x = 2*f x*act Z f x+(f x)^2*div Z x := by
        change (fieldJet (fun y => f y^2 • Z y) x).trace = _
        rw [prod]
        simp only [pow_two,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at derivSq ⊢
        unfold act div
        rw [derivSq]
        ring
      have budget := mul_nonneg (mul_nonneg hq (sq_nonneg (f x))) (sub_nonneg.mpr (gain x hx))
      dsimp [L]
      rw [de]
      nlinarith only [budget,sq_nonneg (act Z f x-m x*f x+q*f x)]
    · have z := (not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      have df := (off hx).1.fderiv_eq (𝕜 := ℝ)
      simp [z,(off hx).2.self_of_nhds,div,fieldJet,Matrix.trace,Matrix.diag,df]
  have integrated := integral_mono (f2.const_mul (q^2)) (il.add (idiv.const_mul q)) point
  change (∫ x, q^2*(f x)^2) ≤ ∫ x, (L x)^2+q*div flux x at integrated
  rwa [integral_const_mul,integral_add il (idiv.const_mul q),integral_const_mul,integral_div_zero sflux cflux,
    mul_zero,add_zero] at integrated

private theorem parameter_bound {t a k b d M : ℝ} (hm : t*(2*k)≤t*a)
    (hb : b-d/2<M) (ht : M≤t*k) : 2*(t*k)≤2*(t*a-b)+d := by
  nlinarith only [hm,hb,ht]

/-- For any transverse phase, one fixed patch works for every large
parameter and every compactly supported test in the patch. -/
theorem transverse_transport_patch {Z : Field} {φ b : Scalar} {z : V}
    (data : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x ∧ ContDiffAt ℝ ∞ φ x ∧ ContinuousAt b x)
    (trans : 0<act Z φ z) :
    ∃ (U : Set V) (k τ₀ : ℝ), IsOpen U ∧ z∈U ∧ 0<k ∧ 0<τ₀ ∧
      ∀ (τ : ℝ), τ₀≤τ → ∀ (f : Scalar), HasCompactSupport f → ContDiff ℝ ∞ f → tsupport f ⊆ U →
        (τ*k)^2 * (∫ x, (f x)^2) ≤ ∫ x, (act Z f x-(τ*act Z φ x-b x)*f x)^2 := by
  let k := act Z φ z/4
  let budget : Scalar := fun x => b x-div Z x/2
  let M := |budget z|+1
  have kz : 0<k := by dsimp [k]; positivity
  have mp : 0<M := by dsimp [M]; positivity
  obtain ⟨sz,sφ,cb⟩ := data.self_of_nhds
  have atPhase : ContinuousAt (act Z φ) z := ((sφ.fderiv_right (m := ∞) (by simp)).clm_apply sz).continuousAt
  have atBudget : ContinuousAt budget z := cb.sub ((div_smooth sz).continuousAt.div_const 2)
  have bound : budget z<M := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  have phase : 2*k<act Z φ z := by dsimp [k]; linarith
  have limits := data.and ((atPhase.eventually (Ioi_mem_nhds phase)).and
    (atBudget.eventually (Iio_mem_nhds bound)))
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp limits
  refine ⟨U,k,M/k,op,mem,kz,div_pos mp kz,?_⟩
  intro τ large f fc sf support
  have tp := (div_pos mp kz).le.trans large
  have spend := (div_le_iff₀ kz).mp large
  apply localized_transport_energy fc sf (mul_nonneg tp kz.le)
  · intro x hx
    obtain ⟨⟨zz,ph,bb⟩,_⟩ := sub (support hx)
    exact ⟨zz,(continuousAt_const.mul ((ph.fderiv_right (m := ∞) (by simp)).clm_apply zz).continuousAt).sub bb⟩
  · intro x hx
    have h := sub (support hx)
    have mult := mul_le_mul_of_nonneg_left h.2.1.le tp
    have spend' : b x-div Z x/2<M := h.2.2
    exact parameter_bound mult spend' spend

/-- Either orientation of a non-characteristic surface gives the same
squared estimate for the original operator. -/
theorem transverse_transport_patch_ne {Z : Field} {φ b : Scalar} {z : V}
    (data : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x ∧ ContDiffAt ℝ ∞ φ x ∧ ContinuousAt b x)
    (trans : act Z φ z≠0) :
    ∃ (U : Set V) (k τ₀ : ℝ), IsOpen U ∧ z∈U ∧ 0<k ∧ 0<τ₀ ∧
      ∀ (τ : ℝ), τ₀≤τ → ∀ (f : Scalar), HasCompactSupport f → ContDiff ℝ ∞ f → tsupport f ⊆ U →
        (τ*k)^2 * (∫ x, (f x)^2) ≤ ∫ x, (act Z f x-(τ*act Z φ x-b x)*f x)^2 := by
  rcases lt_or_gt_of_ne trans with neg|pos
  · have signs (f : Scalar) (x : V) : act (-Z) f x = -act Z f x := by simp [act]
    have flip : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (-Z) x ∧ ContDiffAt ℝ ∞ φ x ∧ ContinuousAt (-b) x :=
      data.mono fun x ⟨zz,pp,bb⟩ => ⟨zz.neg,pp,bb.neg⟩
    obtain ⟨U,k,t,op,mem,kp,tp,est⟩ := transverse_transport_patch flip (by rw [signs]; exact neg_pos.mpr neg)
    refine ⟨U,k,t,op,mem,kp,tp,?_⟩
    intro τ large f fc sf support
    apply (est τ large f fc sf support).trans_eq
    apply integral_congr_ae
    filter_upwards with x
    simp only [signs,Pi.neg_apply]
    ring
  · exact transverse_transport_patch data pos

open QSR.FluxTransport QSR.Rotation QSR.RotationCurl

/-- For a physical smooth regular point with (B·u) B(h+2p) nonzero, the
flux is a non-characteristic phase and the coefficient b is exactly the
zeroth-order term of the physical defect equation for Kψ. -/
theorem physical_transverse_flux_patch {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0)
    (nonzero : tokamakGeneratorDot B u z * act B (totalPressure p B) z≠0) :
    let T := totalPressure p B
    let Z : Field := fun x => B x ×₃ grad T x
    ∃ (P C : ℝ → ℝ) (U : Set V) (k τ₀ : ℝ), IsOpen U ∧ z∈U ∧ U⊆Ω ∧
      (∀ x∈U, TokamakRegularProfileAt Ω B u p ψ P C x) ∧ 0<k ∧ 0<τ₀ ∧
      ∀ (τ : ℝ), τ₀≤τ → ∀ (f : Scalar), HasCompactSupport f → ContDiff ℝ ∞ f → tsupport f ⊆ U →
        (τ*k)^2 * (∫ x, (f x)^2) ≤ ∫ x, (act Z f x-(τ*act Z ψ x-deriv C (ψ x)*act B T x)*f x)^2 := by
  intro T Z
  obtain ⟨P,_,profiles⟩ := strongQS_regular_interface_profiles dom equ qs
  obtain ⟨C,profile⟩ := profiles z inside regular
  let b : Scalar := fun x => deriv C (ψ x)*act B T x
  have data : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x ∧ ContDiffAt ℝ ∞ ψ x ∧ ContinuousAt b x := by
    filter_upwards [profile] with x point
    have sb := smoothAt_of_near equ.smoothB (subset_closure point.mem)
    have hp := smoothAt_of_near equ.smoothP (subset_closure point.mem)
    have sψ := smoothAt_of_near qs.flux.smoothFlux (subset_closure point.mem)
    have st : ContDiffAt ℝ ∞ T x := (hp.const_smul (2:ℝ)).add ((dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb)
    have sg : ContDiffAt ℝ ∞ (grad T) x := coordGradient.contDiff.contDiffAt.comp x (st.fderiv_right (m:=∞) (by simp))
    refine ⟨(crossCLM.contDiff.contDiffAt.comp x sb).clm_apply sg,sψ,?_⟩
    exact (((deriv_smooth point.smoothC).comp x sψ).mul
      ((st.fderiv_right (m:=∞) (by simp)).clm_apply sb)).continuousAt
  have tran := (tokamak_regular_transverse_transport dom equ qs profile (0:V) (0:V)).1
  have nz : act Z ψ z≠0 := by
    change act (fun y => B y ×₃ grad (totalPressure p B) y) ψ z ≠ 0
    rw [tran,← profile.self_of_nhds.generator,neg_mul]
    exact neg_ne_zero.mpr nonzero
  obtain ⟨W,k,t,op,mem,kp,tp,est⟩ := transverse_transport_patch_ne data nz
  obtain ⟨U,sub,ou,mu⟩ := mem_nhds_iff.mp profile
  exact ⟨P,C,W∩U,k,t,op.inter ou,⟨mem,mu⟩,fun x hx => (sub hx.2).mem,fun x hx => sub hx.2,
    kp,tp,fun τ h f fc sf supp => est τ h f fc sf (fun x hx => (supp hx).1)⟩

/-- Undo the exponential conjugation on the compact test, without requiring
the physical phase or magnetic coefficients to be smooth outside the patch. -/
theorem physical_weighted_transport {Z : Field} {φ b : Scalar} {U : Set V} {k τ : ℝ}
    (phase : ∀ x∈U, ContDiffAt ℝ ∞ φ x)
    (coercive : ∀ f : Scalar, HasCompactSupport f → ContDiff ℝ ∞ f → tsupport f⊆U →
      (τ*k)^2 * (∫ x, (f x)^2) ≤ ∫ x, (act Z f x-(τ*act Z φ x-b x)*f x)^2)
    {w : Scalar} (wc : HasCompactSupport w) (sw : ContDiff ℝ ∞ w) (support : tsupport w⊆U) :
    (τ*k)^2 * (∫ x, (Real.exp (τ*φ x)*w x)^2) ≤
      ∫ x, (Real.exp (τ*φ x)*(act Z w x+b x*w x))^2 := by
  let f : Scalar := fun x => Real.exp (τ*φ x)*w x
  have off {x : V} (hx : x∉tsupport w) : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [f,hy]
  have supp : tsupport f ⊆ tsupport w := by
    intro x hx
    by_contra out
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (off out)) hx
  have cf : HasCompactSupport f := wc.of_isClosed_subset (isClosed_tsupport _) supp
  have sf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases h : x∈tsupport w
    · exact ((contDiffAt_const.mul (phase x (support h))).exp).mul sw.contDiffAt
    exact contDiffAt_const.congr_of_eventuallyEq (off h)
  apply (coercive f cf sf (supp.trans support)).trans_eq
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈tsupport w
  · have d := DFunLike.congr_fun ((((phase x (support hx)).differentiableAt (by simp)).hasFDerivAt.const_mul τ).exp.mul
      ((sw.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt).fderiv (Z x)
    dsimp only [act,f]
    rw [d]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  · have hw := not_mem_tsupport_iff_eventuallyEq.mp hx
    have hf := off hx
    simp [act,hf.fderiv_eq (𝕜 := ℝ),hw.fderiv_eq (𝕜 := ℝ),hf.self_of_nhds,hw.self_of_nhds]

/-- Localized flux-defect estimate at a true transverse point. Its right
side contains the first derivative of the corrected magnetic field and the
cutoff derivative. All constants and the patch precede the cutoff and τ. -/
theorem physical_flux_defect_energy {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0)
    (nonzero : tokamakGeneratorDot B u z * act B (totalPressure p B) z≠0) (a o : V) :
    let T := totalPressure p B
    let Z : Field := fun x => B x ×₃ grad T x
    let X := K a o
    let δ := act X ψ
    let A := corrected X B p
    let s := act X T
    let g := act B T
    ∃ (C : ℝ → ℝ) (U : Set V) (k τ₀ : ℝ), IsOpen U ∧ z∈U ∧ U⊆Ω ∧ 0<k ∧ 0<τ₀ ∧
      (∀ x∈U, tokamakGeneratorDot B u x=C (ψ x) ∧ s x=2*(B x ⬝ᵥ A x)) ∧
      ∀ (τ : ℝ), τ₀≤τ → ∀ χ : Scalar, HasCompactSupport χ → ContDiff ℝ ∞ χ → tsupport χ⊆U →
        (τ*k)^2*(∫ x, (Real.exp (τ*ψ x)*(χ x*δ x))^2) ≤
        ∫ x, (Real.exp (τ*ψ x)*(act Z χ x*δ x+
          χ x*(-strength B x*act u s x+g x*(A x ⬝ᵥ u x)-C (ψ x)*act A T x)))^2 := by
  intro T Z X δ A s g
  obtain ⟨P,C,U,k,t,op,mem,sub,profiles,kp,tp,est⟩ := physical_transverse_flux_patch dom equ qs inside regular nonzero
  have near (x : V) (hx : x∈U) : ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact profiles y hy
  have identities (x : V) (hx : x∈U) := tokamak_regular_transverse_transport dom equ qs (near x hx) a o
  have sψ (x : V) (hx : x∈U) := smoothAt_of_near qs.flux.smoothFlux (subset_closure (sub hx))
  have sx : ContDiff ℝ ∞ X := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have sd (x : V) (hx : x∈U) : ContDiffAt ℝ ∞ δ x := ((sψ x hx).fderiv_right (m := ∞) (by simp)).clm_apply sx.contDiffAt
  refine ⟨C,U,k,t,op,mem,sub,kp,tp,fun x hx => ⟨(profiles x hx).generator,(identities x hx).2.1⟩,?_⟩
  intro τ large χ cc sc supp
  let w : Scalar := fun x => χ x*δ x
  have off {x : V} (h : x∉tsupport χ) : w =ᶠ[𝓝 x] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [w,hy]
  have narrow : tsupport w ⊆ tsupport χ := by
    intro x hx
    by_contra out
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (off out)) hx
  have sw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases h : x∈tsupport χ
    · exact sc.contDiffAt.mul (sd x (supp h))
    exact contDiffAt_const.congr_of_eventuallyEq (off h)
  have weighted := physical_weighted_transport sψ (est τ large) (cc.mul_right (f' := δ)) sw (narrow.trans supp)
  apply weighted.trans_eq
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x∈tsupport χ
  · have trans := (identities x (supp hx)).2.2
    change act Z δ x = -(strength B x)*act u s x+g x*(A x ⬝ᵥ u x)-C (ψ x)*act A T x-deriv C (ψ x)*g x*δ x at trans
    have prod := DFunLike.congr_fun (((sc.contDiffAt (x := x)).differentiableAt (by simp)).hasFDerivAt.mul
      ((sd x (supp hx)).differentiableAt (by simp)).hasFDerivAt).fderiv (Z x)
    have eqn : act Z w x = χ x*act Z δ x+δ x*act Z χ x := by
      simpa only [act,w,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using prod
    change (Real.exp (τ*ψ x)*(act Z w x+deriv C (ψ x)*g x*w x))^2=_
    rw [eqn,trans]
    dsimp only [w]
    ring
  · have hχ := not_mem_tsupport_iff_eventuallyEq.mp hx
    have hw := off hx
    change (Real.exp (τ*ψ x)*(act Z w x+deriv C (ψ x)*g x*w x))^2=_
    simp [act,hw.fderiv_eq (𝕜 := ℝ),hχ.fderiv_eq (𝕜 := ℝ),hw.self_of_nhds,hχ.self_of_nhds]

#print axioms localized_transport_energy
#print axioms transverse_transport_patch
#print axioms transverse_transport_patch_ne
#print axioms physical_transverse_flux_patch
#print axioms physical_weighted_transport
#print axioms physical_flux_defect_energy
end QSR.TokamakTransverseEnergy
