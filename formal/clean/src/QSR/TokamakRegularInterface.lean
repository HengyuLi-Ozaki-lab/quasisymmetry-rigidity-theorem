import QSR.ProfileCurrent
import QSR.RotationCurl
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Regular interior flux interfaces. The physical scalar B·u is recovered
as a one-variable flux profile from the actual field equations. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Current QSR.Rotation QSR.RotationVariation QSR.RotationCurl QSR.FluxTransport
open Filter Set Matrix Function Metric
open scoped ContDiff Topology
open private parallel_of_cross from QSR.AxisStrength

/-- Physical dot product of the input strong generator and the magnetic field. -/
def tokamakGeneratorDot (B u : Field) (x : V) := u x ⬝ᵥ B x

/-- Coefficient in J=σB−P'u, with no denominator involving C or P'. -/
def tokamakRegularSigma (B u : Field) (P : ℝ → ℝ) (ψ : Scalar) (x : V) :=
  (B x ⬝ᵥ (current B x + deriv P (ψ x) • u x))/strength B x

private theorem grad_regular {ψ : Scalar} {x : V} (hn : grad ψ x≠0) : fderiv ℝ ψ x≠0 := by
  intro z; exact hn (by funext i; simp [grad,z])

private theorem dot_smooth {B u : Field} {x : V} (sb : ContDiffAt ℝ ∞ B x) (su : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (tokamakGeneratorDot B u) x := (dotCLM.contDiff.contDiffAt.comp x su).clm_apply sb

/-- The cross product, force balance and covector equations alone determine the
current and the differential of C at every regular point, including C=P'=0. -/
theorem tokamak_regular_current {Ω : Set V} {B u : Field} {p ψ : Scalar} {P : ℝ → ℝ} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x∈Ω)
    (matchP : ∀ y∈closure Ω, p y=P (ψ y)) (hn : grad ψ x≠0) :
    let t := deriv P (ψ x)
    let σ := tokamakRegularSigma B u P ψ x
    ContDiffAt ℝ ∞ P (ψ x) ∧ current B x=σ • B x-t • u x ∧
      fderiv ℝ (tokamakGeneratorDot B u) x=(-σ) • fderiv ℝ ψ x ∧
      currentRatio B x=σ-t*tokamakGeneratorDot B u x/strength B x := by
  intro t σ
  obtain ⟨sp,dp⟩ := regular_pressure_profile ho he hq.flux hx matchP (grad_regular hn)
  have gp : grad p x=t • grad ψ x := funext fun i => DFunLike.congr_fun dp (basisVec i)
  have fj : current B x ×₃ B x=t • (B x ×₃ u x) := by rw [hq.crossEq x hx,← gp]; exact he.force x hx
  have c0 : B x ×₃ (current B x + t • u x)=0 := by
    rw [map_add,map_smul,← cross_anticomm (current B x) (B x),fj]
    simp
  have line : current B x+t • u x=σ • B x := parallel_of_cross (he.nonzero x (subset_closure hx)) c0
  have decomp : current B x=σ • B x-t • u x := eq_sub_of_add_eq line
  have cov := hq.covectorEq x hx
  change current B x ×₃ u x+grad (tokamakGeneratorDot B u) x=0 at cov
  rw [decomp,LinearMap.map_sub₂,LinearMap.map_smul₂,LinearMap.map_smul₂,cross_self,smul_zero,sub_zero,hq.crossEq x hx] at cov
  have gd : grad (tokamakGeneratorDot B u) x=(-σ) • grad ψ x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right cov
  refine ⟨sp,decomp,?_,?_⟩
  · ext v; rw [ContinuousLinearMap.smul_apply,← eval_grad,← eval_grad,gd,dotProduct_smul]
  · have nz : strength B x≠0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
    change (current B x ⬝ᵥ B x)/strength B x=_
    rw [decomp,sub_dotProduct,smul_dotProduct,smul_dotProduct]
    change (σ*strength B x-t*tokamakGeneratorDot B u x)/strength B x=_
    field_simp

private theorem force_along_fiber {F : Scalar} {A : V →L[ℝ] ℝ} {x y z : V} {r : ℝ}
    (hy : y∈ball x r) (hz : z∈ball x r) (level : A (z-y)=0)
    (d : ∀ w∈ball x r, ∃ c : ℝ, HasFDerivAt F (c • A) w) : F z=F y := by
  let line := fun t : ℝ => y+t • (z-y)
  have dl (t : ℝ) : HasDerivAt line (z-y) t := by
    simpa [line] using (((hasDerivAt_id t).smul_const (z-y)).const_add y)
  have land (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : line t∈ball x r := by
    have h := convex_ball x r hy hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    dsimp [line]; module
  have dd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (F ∘ line) 0 t := by
    obtain ⟨c,hc⟩ := d _ (land t ht)
    simpa [level] using hc.comp_hasDerivAt t (dl t)
  have s := constant_of_has_deriv_right_zero (fun t ht => (dd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [line,Function.comp_def] using s

/-- A smooth scalar whose differential is locally proportional to a nonzero
flux differential factors through the flux in a genuine full neighborhood. -/
theorem tokamak_factor_regular_flux {f ψ : Scalar} {x : V}
    (sf : ContDiffAt ℝ ∞ f x) (sψ : ContDiffAt ℝ ∞ ψ x) (hx : fderiv ℝ ψ x ≠ 0)
    (near : ∀ᶠ z in 𝓝 x, ∃ c : ℝ, HasFDerivAt f (c • fderiv ℝ ψ z) z) :
    ∃ C : ℝ → ℝ, ContDiffAt ℝ ∞ C (ψ x) ∧ f =ᶠ[𝓝 x] C ∘ ψ := by
  let A := fderiv ℝ ψ x
  obtain ⟨w,hw⟩ : ∃ w, A w≠0 := by
    by_contra! h; exact hx (ContinuousLinearMap.ext h)
  let v := (A w)⁻¹ • w
  have av : A v=1 := by simp [v,hw]
  let F := fun y : V => y+(ψ y-ψ x-A (y-x)) • v
  have ef : F x=x := by simp [F]
  have da : HasFDerivAt (fun y : V => A (y-x)) A x := by simpa [Function.comp_def] using A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  have ar : HasFDerivAt (fun y : V => ψ y-ψ x-A (y-x)) (0 : V →L[ℝ] ℝ) x := by
    simpa [A] using ((sψ.differentiableAt (by simp)).hasFDerivAt.sub_const (ψ x)).sub da
  have hs : ContDiffAt ℝ ∞ F x := contDiffAt_id.add (((sψ.sub contDiffAt_const).sub
    (A.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have idD : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) x := by
    have zr : (0 : V →L[ℝ] ℝ).smulRight v = 0 := by ext z i; simp
    have finished := (hasFDerivAt_id x).add (ar.smul_const v)
    rw [zr,add_zero] at finished
    exact finished
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let G := hs.localInverse idD one
  have gx : G x=x := by simpa only [ef] using hs.localInverse_apply_image idD one
  have gs : ContDiffAt ℝ ∞ G x := ef ▸ hs.to_localInverse idD one
  have gt : Tendsto G (𝓝 x) (𝓝 x) := by simpa only [gx] using gs.continuousAt.tendsto
  have left : ∀ᶠ y in 𝓝 x, G (F y)=y := (hs.hasStrictFDerivAt' idD one).eventually_left_inverse
  have right : ∀ᶠ z in 𝓝 x, F (G z)=z := ef ▸ (hs.hasStrictFDerivAt' idD one).eventually_right_inverse
  have exactF (y : V) : A (F y-x)=ψ y-ψ x := by simp [F,map_sub,map_add,av]; ring
  have aff : (ψ ∘ G) =ᶠ[𝓝 x] fun z => ψ x+A (z-x) := by
    filter_upwards [right] with z rz
    have h := exactF (G z); rw [rz] at h
    simp only [Function.comp_apply]; linarith
  have dψ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y :=
    ((sψ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by norm_num)).mono fun _ h => h.differentiableAt le_rfl
  have dg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
    ((gs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by norm_num)).mono fun _ h => h.differentiableAt le_rfl
  have jet : ∀ᶠ z in 𝓝 x, ∃ c : ℝ, HasFDerivAt (f ∘ G) (c • A) z := by
    filter_upwards [gt.eventually near,gt.eventually dψ,dg,eventually_eventually_nhds.mpr aff] with z hz dΨ dz eqz
    obtain ⟨c,hc⟩ := hz
    have affine : HasFDerivAt (fun u : V => ψ x+A (u-x)) A z := by
      simpa [Function.comp_def] using (A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)).const_add (ψ x)
    have dcomp : (fderiv ℝ ψ (G z)).comp (fderiv ℝ G z)=A :=
      (dΨ.hasFDerivAt.comp z dz.hasFDerivAt).unique (affine.congr_of_eventuallyEq eqz)
    refine ⟨c,?_⟩
    simpa only [ContinuousLinearMap.smul_comp,dcomp] using hc.comp z dz.hasFDerivAt
  obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp jet
  let sec := fun t : ℝ => x+(t-ψ x) • v
  have sec0 : sec (ψ x)=x := by simp [sec]
  let C := f ∘ G ∘ sec
  have ds : ContDiff ℝ ∞ sec := contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have ct : ContDiffAt ℝ ∞ C (ψ x) := by
    apply ContDiffAt.comp (g:=f)
    · simpa only [Function.comp_apply,sec0,gx] using sf
    · exact (sec0 ▸ gs).comp _ ds.contDiffAt
  refine ⟨C,ct,?_⟩
  have ft : Tendsto F (𝓝 x) (𝓝 x) := by simpa only [ef] using hs.continuousAt.tendsto
  have st : Tendsto (sec ∘ ψ) (𝓝 x) (𝓝 x) := by simpa only [Function.comp_apply,sec0] using (ds.continuous.continuousAt.comp sψ.continuousAt).tendsto
  filter_upwards [left,ft.eventually (ball_mem_nhds x rp),st.eventually (ball_mem_nhds x rp)] with y ly fy sy
  have level : A (sec (ψ y)-F y)=0 := by
    have b := exactF y; rw [map_sub] at b
    simp [sec,av,map_sub,map_add]; linarith
  have same := force_along_fiber fy sy level (fun _ h => ball h)
  change f y = f (G (sec (ψ y)))
  simpa only [Function.comp_apply,ly] using same.symm

/-- Parallel current as a function of the flux value and field strength. -/
def tokamakRegularLambda (P C : ℝ → ℝ) (w : ℝ × ℝ) :=
  -deriv C w.1 - deriv P w.1*C w.1/w.2

/-- The same local C and the original global pressure representative can be
used throughout an open neighborhood of each regular interior point. -/
structure TokamakRegularProfileAt (Ω : Set V) (B u : Field) (p ψ : Scalar) (P C : ℝ → ℝ) (x : V) : Prop where
  mem : x∈Ω
  regular : grad ψ x≠0
  pressure : p x=P (ψ x)
  generator : tokamakGeneratorDot B u x=C (ψ x)
  smoothP : ContDiffAt ℝ ∞ P (ψ x)
  smoothC : ContDiffAt ℝ ∞ C (ψ x)
  dp : fderiv ℝ p x=deriv P (ψ x) • fderiv ℝ ψ x
  dc : fderiv ℝ (tokamakGeneratorDot B u) x=deriv C (ψ x) • fderiv ℝ ψ x
  parallelCoeff : tokamakRegularSigma B u P ψ x = -deriv C (ψ x)
  currentEq : current B x=(-deriv C (ψ x)) • B x-deriv P (ψ x) • u x
  ratio : currentRatio B x=tokamakRegularLambda P C (ψ x,strength B x)

theorem strongQS_regular_interface_profiles {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ P : ℝ → ℝ, (∀ y∈closure Ω, p y=P (ψ y)) ∧ ∀ x∈Ω, grad ψ x≠0 →
      ∃ C : ℝ → ℝ, ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y := by
  obtain ⟨P,pm⟩ := hq.flux.pressureProfile
  refine ⟨P,pm,?_⟩
  intro x hx hreg
  have dψ (z : V) (hz : z∈Ω) := smoothAt_of_near hq.flux.smoothFlux (subset_closure hz)
  have dc (z : V) (hz : z∈Ω) := dot_smooth (smoothAt_of_near he.smoothB (subset_closure hz))
    (smoothAt_of_near hq.smoothU (subset_closure hz))
  have gr : ContinuousAt (grad ψ) x := coordGradient.continuous.continuousAt.comp
    ((dψ x hx).fderiv_right (m:=∞) (by simp)).continuousAt
  have domainGerm : ∀ᶠ z in 𝓝 x, z∈Ω := ho.isOpen.mem_nhds hx
  have inside := domainGerm.and (gr.eventually_ne hreg)
  obtain ⟨C,_,cm⟩ := tokamak_factor_regular_flux (f:=tokamakGeneratorDot B u) (ψ:=ψ)
    (dc x hx) (dψ x hx) (grad_regular hreg) (by
      filter_upwards [inside] with z hz
      obtain ⟨_,_,jet,_⟩ := tokamak_regular_current ho he hq hz.1 pm hz.2
      exact ⟨_,jet ▸ ((dc z hz.1).differentiableAt (by simp)).hasFDerivAt⟩)
  refine ⟨C,?_⟩
  filter_upwards [inside,eventually_eventually_nhds.mpr cm] with y hy cg
  obtain ⟨sp,j,dc0,ratio⟩ := tokamak_regular_current ho he hq hy.1 pm hy.2
  have der := regular_pressure_profile ho he hq.flux hy.1 pm (grad_regular hy.2)
  have r := grad_regular hy.2
  have cp := QSR.RegularProfile.contDiffAt_of_factor (by simp : (1:WithTop ℕ∞)≤∞) (dc y hy.1) (dψ y hy.1) r cg
  have cd := QSR.RegularProfile.fderiv_of_factor (by simp : (1:WithTop ℕ∞)≤∞) (dc y hy.1) (dψ y hy.1) r cg
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ ψ y v≠0 := by by_contra! h; exact r (ContinuousLinearMap.ext h)
  have scalar := DFunLike.congr_fun (dc0.symm.trans cd) v
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul] at scalar
  have value := mul_right_cancel₀ hv scalar
  have sys : tokamakRegularSigma B u P ψ y = -deriv C (ψ y) := by linarith only [value]
  refine ⟨hy.1,hy.2,pm y (subset_closure hy.1),cg.self_of_nhds,sp,cp,der.2,cd,sys,?_,?_⟩
  · rwa [← sys]
  · rw [ratio,sys,cg.self_of_nhds]; rfl

private theorem deriv_smooth {P : ℝ → ℝ} {r : ℝ} (h : ContDiffAt ℝ ∞ P r) :
    ContDiffAt ℝ ∞ (deriv P) r :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

private theorem lambda_smooth {P C : ℝ → ℝ} {r h : ℝ} (hp : ContDiffAt ℝ ∞ P r)
    (hc : ContDiffAt ℝ ∞ C r) (nz : h≠0) : ContDiffAt ℝ ∞ (tokamakRegularLambda P C) (r,h) := by
  exact ((deriv_smooth hc).comp (r,h) contDiffAt_fst).neg.sub
    ((((deriv_smooth hp).comp (r,h) contDiffAt_fst).mul (hc.comp (r,h) contDiffAt_fst)).div contDiffAt_snd nz)

/-- The derivatives of the true two-variable parallel current profile at
(ψ,h), in the two standard coordinate directions. -/
def tokamakRegularLambdaFlux (P C : ℝ → ℝ) (ψ : Scalar) (B : Field) (x : V) :=
  fderiv ℝ (tokamakRegularLambda P C) (ψ x,strength B x) (1,0)

def tokamakRegularLambdaStrength (P C : ℝ → ℝ) (ψ : Scalar) (B : Field) (x : V) :=
  fderiv ℝ (tokamakRegularLambda P C) (ψ x,strength B x) (0,1)

private theorem ratio_action {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ → ℝ} {x : V}
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (reg : ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y) (X : Field) :
    act X (currentRatio B) x=tokamakRegularLambdaFlux P C ψ B x*act X ψ x+
      tokamakRegularLambdaStrength P C ψ B x*act X (strength B) x := by
  have point := reg.self_of_nhds
  have sh : ContDiffAt ℝ ∞ (strength B) x := by
    have sb := smoothAt_of_near he.smoothB (subset_closure point.mem)
    exact (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb
  have nc := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure point.mem))
  have smooth := lambda_smooth point.smoothP point.smoothC (show strength B x≠0 from nc)
  have coords := ((smoothAt_of_near hq.flux.smoothFlux (subset_closure point.mem)).differentiableAt
    (by simp)).hasFDerivAt.prodMk (sh.differentiableAt (by simp)).hasFDerivAt
  have d := (smooth.differentiableAt (by simp)).hasFDerivAt.comp x coords
  have factor : currentRatio B =ᶠ[𝓝 x] (tokamakRegularLambda P C) ∘ (fun y => (ψ y,strength B y)) :=
    reg.mono fun _ hy => hy.ratio
  have jet := DFunLike.congr_fun (d.congr_of_eventuallyEq factor).fderiv (X x)
  let a := act X ψ x
  let b := act X (strength B) x
  let D := fderiv ℝ (tokamakRegularLambda P C) (ψ x,strength B x)
  change act X (currentRatio B) x=D (a,b) at jet
  have pair : ((a,b) : ℝ × ℝ)=a • (1,0)+b • (0,1) := by simp
  rw [jet,pair,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  dsimp only [tokamakRegularLambdaFlux,tokamakRegularLambdaStrength,a,b,D]; ring

open private rot_d from QSR.RotationCurl
/-- These three identities hold pointwise throughout the regular interior
patch. The divergence and curl right sides use only the values of U and δ.
The transport Bδ requires neither C nor P' to be nonzero. -/
theorem tokamak_regular_div_curl_transport {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ → ℝ} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (reg : ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y) (a o : V) :
    let X := K a o
    let U := corrected X B p
    let δ := act X ψ x
    let h := strength B x
    let t := deriv P (ψ x)
    let s := 2*(B x ⬝ᵥ U x)
    let lr := tokamakRegularLambdaFlux P C ψ B x
    let lh := tokamakRegularLambdaStrength P C ψ B x
    act B (act X ψ) x = -(U x ⬝ᵥ grad ψ x) ∧
    (fieldJet U x).trace= -(t*(U x ⬝ᵥ grad ψ x))/h - (t*δ)*alongB B x/h^2 ∧
    current U x=currentRatio B x • U x+
      (lh*s+(lr-2*t*lh)*δ) • B x+(1/h) • (U x ×₃ grad p x)-
      (s/h^2) • (B x ×₃ grad p x)+((t*δ)/h^2) • (B x ×₃ grad (totalPressure p B) x) := by
  intro X U δ h t s lr lh
  have point := reg.self_of_nhds
  have hy := point.mem
  have pressure (F : Field) : act F p x=t*act F ψ x := DFunLike.congr_fun point.dp (F x)
  have k := scalar_eq_dot he hy a o
  change act X (strength B) x+2*act X p x=s at k
  have kl := ratio_action he hq reg X
  change act X (currentRatio B) x=lr*δ+lh*act X (strength B) x at kl
  have kp : act X p x=t*δ := pressure X
  have ks : act X (strength B) x=s-2*t*δ := by linarith only [k,kp]
  have ratioD : act X (currentRatio B) x=lh*s+(lr-2*t*lh)*δ := by rw [kl,ks]; ring
  have tu : act U p x=t*(U x ⬝ᵥ grad ψ x) := by rw [pressure,eval_grad]; rfl
  have bt : act B ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [ho.isOpen.mem_nhds hy] with y inside
    exact (eval_grad ψ y (B y)).symm.trans (hq.flux.fieldTangent y inside)
  have xt : act X (act B ψ) x=0 := by simp [act,bt.fderiv_eq (𝕜:=ℝ)]
  have sb := smoothAt_of_near he.smoothB (subset_closure hy)
  have sψ := smoothAt_of_near hq.flux.smoothFlux (subset_closure hy)
  have bracket := commutator (rot_d a o x).differentiableAt (sb.differentiableAt (by simp))
    (sψ.of_le (show (2:WithTop ℕ∞) ≤ ∞ by decide))
  have tU : U x ⬝ᵥ grad ψ x = act (variation X B) ψ x := by
    change (variation X B x + (act X p x/h) • B x) ⬝ᵥ grad ψ x=_
    rw [add_dotProduct,smul_dotProduct,hq.flux.fieldTangent x hy,smul_zero,add_zero,eval_grad]; rfl
  refine ⟨?_,?_,?_⟩
  · change act X (act B ψ) x=act (variation X B) ψ x+act B (act X ψ) x at bracket
    rw [xt,← tU] at bracket
    linarith
  · have orig := corrected_divergence ho he hy a o
    change (fieldJet U x).trace= -(act U p x)/h-act X p x*alongB B x/h^2 at orig
    rwa [tu,kp] at orig
  · have orig := corrected_curl ho he hy a o
    change current U x=currentRatio B x • U x+act X (currentRatio B) x • B x+
      (1/h) • (U x ×₃ grad p x)-(scalarVariation X B p x/h^2) • (B x ×₃ grad p x)+
      (act X p x/h^2) • (B x ×₃ grad (totalPressure p B) x) at orig
    have dot : scalarVariation X B p x=s := scalar_eq_dot he hy a o
    rwa [ratioD,dot,kp] at orig

/-- The derivatives in the zeroth-order system are actual flux and strength
derivatives of the reconstructed physical profile. -/
theorem tokamak_regular_lambda_partials {P C : ℝ → ℝ} {r h : ℝ}
    (hp : ContDiffAt ℝ ∞ P r) (hc : ContDiffAt ℝ ∞ C r) (nz : h≠0) :
    let D := fderiv ℝ (tokamakRegularLambda P C) (r,h)
    D (1,0) = -deriv (deriv C) r-(deriv (deriv P) r*C r+deriv P r*deriv C r)/h ∧
    D (0,1) = deriv P r*C r/h^2 := by
  intro D
  have dC := ((deriv_smooth hc).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    (r,h) (hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=(r,h)))
  have dP := ((deriv_smooth hp).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    (r,h) (hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=(r,h)))
  have d0 := (hc.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    (r,h) (hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=(r,h)))
  have inverse := (hasDerivAt_inv nz).comp_hasFDerivAt (r,h) (hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℝ) (p:=(r,h)))
  have full := (dC.neg.sub ((dP.mul d0).mul inverse)).fderiv
  change D = _ at full
  rw [full]
  constructor <;> simp [Function.comp_def,smul_eq_mul,div_eq_mul_inv]
  ring

private theorem total_action {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x∈Ω) (F : Field) :
    act F (totalPressure p B) x=2*act F p x+act F (strength B) x := by
  have sb := smoothAt_of_near he.smoothB (subset_closure hx)
  have sp := (smoothAt_of_near he.smoothP (subset_closure hx)).differentiableAt (by simp)
  have h : ContDiffAt ℝ ∞ (strength B) x := (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb
  have d := DFunLike.congr_fun ((sp.hasFDerivAt.const_mul 2).add (h.differentiableAt (by simp)).hasFDerivAt).fderiv (F x)
  simpa only [act,totalPressure,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] using d

/-- Transverse transport used in the non-isodynamic interface cases. Both
equations remain valid on the zero set of the toroidal covector C. -/
theorem tokamak_regular_transverse_transport {Ω : Set V} {B u : Field} {p ψ : Scalar} {P C : ℝ → ℝ} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (reg : ∀ᶠ y in 𝓝 x, TokamakRegularProfileAt Ω B u p ψ P C y) (a o : V) :
    let T := totalPressure p B
    let Z := fun y => B y ×₃ grad T y
    let X := K a o
    let U := corrected X B p
    let s := act X T
    let g := act B T x
    let δ := act X ψ
    act Z ψ x= -C (ψ x)*g ∧ s x=2*(B x ⬝ᵥ U x) ∧
      act Z δ x= -(strength B x)*act u s x+g*(U x ⬝ᵥ u x)-C (ψ x)*act U T x-deriv C (ψ x)*g*δ x := by
  intro T Z X U s g δ
  let W := variation X B
  have point := reg.self_of_nhds
  have zt (y : V) (obs : TokamakRegularProfileAt Ω B u p ψ P C y) : act u T y=0 := by
    have id := interior_identities ho he hq obs.mem
    have up : act u p y=deriv P (ψ y)*act u ψ y := DFunLike.congr_fun obs.dp (u y)
    rw [total_action he obs.mem u,up]
    change 2*(deriv P (ψ y)*fderiv ℝ ψ y (u y))+fderiv ℝ (fun z => B z ⬝ᵥ B z) y (u y)=0
    rw [id.1,id.2.2.1]; ring
  have zline (y : V) (obs : TokamakRegularProfileAt Ω B u p ψ P C y) :
      act Z ψ y= -tokamakGeneratorDot B u y*act B T y := by
    change fderiv ℝ ψ y (B y ×₃ grad T y) = _
    rw [← eval_grad,← hq.crossEq y obs.mem,cross_dot_cross,dotProduct_comm (grad T y) (u y),
      eval_grad,show fderiv ℝ T y (u y)=0 from zt y obs,mul_zero,zero_sub,dotProduct_comm (grad T y) (B y),
      eval_grad,dotProduct_comm (B y) (u y)]
    dsimp only [act,tokamakGeneratorDot]; ring
  refine ⟨by simpa only [← point.generator] using zline x point,?_,?_⟩
  · have k := scalar_eq_dot he point.mem a o
    change act X (strength B) x+2*act X p x=_ at k
    rw [show s x=2*act X p x+act X (strength B) x from total_action he point.mem X]; linarith only [k]
  have sb := smoothAt_of_near he.smoothB (subset_closure point.mem)
  have hp := smoothAt_of_near he.smoothP (subset_closure point.mem)
  have ht : ContDiffAt ℝ ∞ T x := (hp.const_smul (2:ℝ)).add ((dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb)
  have gradT : ContDiffAt ℝ ∞ (grad T) x := coordGradient.contDiff.contDiffAt.comp x (ht.fderiv_right (m:=∞) (by simp))
  have sz : ContDiffAt ℝ ∞ Z x := (crossCLM.contDiff.contDiffAt.comp x sb).clm_apply gradT
  have sc := dot_smooth sb (smoothAt_of_near hq.smoothU (subset_closure point.mem))
  have sg : ContDiffAt ℝ ∞ (act B T) x := (ht.fderiv_right (m:=∞) (by simp)).clm_apply sb
  have Cg := ((sc.differentiableAt (by simp)).hasFDerivAt.neg.mul (sg.differentiableAt (by simp)).hasFDerivAt)
  have east := DFunLike.congr_fun (Cg.congr_of_eventuallyEq (reg.mono zline)).fderiv (X x)
  have cx : act X (tokamakGeneratorDot B u) x=deriv C (ψ x)*δ x := DFunLike.congr_fun point.dc (X x)
  change act X (act Z ψ) x = _ at east
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    smul_eq_mul] at east
  change act X (act Z ψ) x = -(tokamakGeneratorDot B u x)*act X (act B T) x + g*(-act X (tokamakGeneratorDot B u) x) at east
  have dx := (rot_d a o x).differentiableAt
  have ds := smoothAt_of_near hq.flux.smoothFlux (subset_closure point.mem)
  have two : (2 : WithTop ℕ∞) ≤ ∞ := by decide
  have bz := commutator dx (sz.differentiableAt (by simp)) (ds.of_le two)
  have bg := commutator dx (sb.differentiableAt (by simp)) (ht.of_le two)
  change act X (act Z ψ) x=act (variation X Z) ψ x+act Z δ x at bz
  change act X (act B T) x=act W T x+act B s x at bg
  have vz : variation X Z x=W x ×₃ grad T x+B x ×₃ grad s x := by
    rw [show variation X Z x = _ from variation_cross (sb.differentiableAt (by simp)) (gradT.differentiableAt (by simp)) a o,
      rotation_grad (ht.of_le two) a o]
  have zd : act (variation X Z) ψ x= -(W x ⬝ᵥ u x)*g+strength B x*act u s x-tokamakGeneratorDot B u x*act B s x := by
    unfold act
    rw [← eval_grad ψ,vz,← hq.crossEq x point.mem,add_dotProduct,cross_dot_cross,cross_dot_cross]
    rw [dotProduct_comm (grad T x) (u x),eval_grad,show fderiv ℝ T x (u x)=0 from zt x point]
    rw [dotProduct_comm (grad T x) (B x),eval_grad,dotProduct_comm (grad s x) (u x),eval_grad,
      dotProduct_comm (grad s x) (B x),eval_grad,dotProduct_comm (B x) (u x)]
    dsimp only [g,strength,tokamakGeneratorDot,act]; ring
  let c := act X p x/strength B x
  have Uu : U x ⬝ᵥ u x=W x ⬝ᵥ u x+c*tokamakGeneratorDot B u x := by
    change (W x+c • B x) ⬝ᵥ u x=_
    rw [add_dotProduct,smul_dotProduct,dotProduct_comm (B x) (u x)]; rfl
  have UT : act U T x=act W T x+c*g := by change fderiv ℝ T x (W x+c • B x)=_; rw [map_add,map_smul]; rfl
  rw [cx,bg] at east
  rw [zd] at bz
  rw [← point.generator,Uu,UT]
  linarith only [east,bz]

#print axioms tokamak_regular_current
#print axioms tokamak_factor_regular_flux
#print axioms strongQS_regular_interface_profiles
#print axioms tokamak_regular_lambda_partials
#print axioms tokamak_regular_div_curl_transport
#print axioms tokamak_regular_transverse_transport
end QSR.Target
