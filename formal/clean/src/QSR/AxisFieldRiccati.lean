import QSR.AxisClosureMoment
import QSR.AxisEnergyHessian

/-! The signed first-order shear equation in Cartesian derivatives of the original field. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped ContDiff Topology

private theorem len_sq (v : V) : cartLength v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))

private theorem transported_gradient {B : Field} {f : Scalar} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hb : DifferentiableAt ℝ B x) (v : V) :
    fderiv ℝ (grad f) x (B x) ⬝ᵥ v =
      fderiv ℝ (fun y => fderiv ℝ f y (B y)) x v - fderiv ℝ f x (fderiv ℝ B x v) := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have symm := hess_direction hf v (B x)
  unfold fixedDirection at symm
  rw [symm, fderiv_clm_apply hd hb]
  change (fderiv ℝ (coordGradient ∘ fderiv ℝ f) x v) ⬝ᵥ B x =
    fderiv ℝ f x (fderiv ℝ B x v) + fderiv ℝ (fderiv ℝ f) x v (B x) - _
  rw [add_sub_cancel_left, (coordGradient.hasFDerivAt.comp x hd.hasFDerivAt).fderiv, dotProduct_comm]
  let L := fderiv ℝ (fderiv ℝ f) x v
  change B x ⬝ᵥ (fun i => L (basisVec i)) = L (B x)
  have g : (fun i => L (basisVec i)) = grad L x := by funext i; simp [grad,L.hasFDerivAt.fderiv]
  rw [g,eval_grad,L.hasFDerivAt.fderiv]

private theorem dot_derivative {G J : Field} {x : V}
    (hg : DifferentiableAt ℝ G x) (hj : DifferentiableAt ℝ J x) (v : V) :
    fderiv ℝ (fun y => G y ⬝ᵥ J y) x v = fderiv ℝ G x v ⬝ᵥ J x + G x ⬝ᵥ fderiv ℝ J x v := by
  change fderiv ℝ (fun y => dotCLM (G y) (J y)) x v = _
  rw [dotCLM.fderiv_of_bilinear hg hj]
  exact add_comm _ _

theorem normal_plane_expansion {b g j : V} (hg : b ⬝ᵥ g = 0) (hj : b ⬝ᵥ j = 0) :
    ((b ⬝ᵥ b)*(g ⬝ᵥ g)) • j =
      ((b ⬝ᵥ b)*(g ⬝ᵥ j)) • g + ((b ×₃ g) ⬝ᵥ j) • (b ×₃ g) := by
  have eqn : ((b ⬝ᵥ b)*(g ⬝ᵥ g)-(b ⬝ᵥ g)^2) • j =
      ((g ⬝ᵥ g)*(b ⬝ᵥ j)-(b ⬝ᵥ g)*(g ⬝ᵥ j)) • b +
      ((b ⬝ᵥ b)*(g ⬝ᵥ j)-(b ⬝ᵥ g)*(b ⬝ᵥ j)) • g + ((b ×₃ g) ⬝ᵥ j) • (b ×₃ g) := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  simpa [hg,hj] using eqn

private theorem curl_readout (B : Field) (x g : V) (hg : B x ⬝ᵥ g = 0) :
    (B x ×₃ g) ⬝ᵥ fderiv ℝ B x g - g ⬝ᵥ fderiv ℝ B x (B x ×₃ g) =
      (g ⬝ᵥ g)*(B x ⬝ᵥ curl (fieldJet B x)) := by
  have skew (d : Jet) (v w : V) : w ⬝ᵥ (v ᵥ* d) - v ⬝ᵥ (w ᵥ* d) = (v ×₃ w) ⬝ᵥ curl d := by
    simp [curl, cross_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    ring
  have triple (v w : V) : w ×₃ (v ×₃ w) = (w ⬝ᵥ w) • v - (v ⬝ᵥ w) • w := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [← eval_fieldJet, ← eval_fieldJet,skew,triple,hg,zero_smul,sub_zero,smul_dotProduct]
  rfl

private theorem shear_as_ratio (B : Field) (x : V) :
    magneticAxisShear B x =
      (-4 * strength B x ^2 * cartLength (B x) / delta B x) *
      ((grad (strength B) x ⬝ᵥ grad (alongB B) x) / (grad (strength B) x ⬝ᵥ grad (strength B) x)) := by
  simp only [magneticAxisShear, div_pow, len_sq, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv, mul_pow, inv_pow]
  ring


private theorem dir_mul {f g : Scalar} {x : V} (v : V)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  rw [fderiv_mul hf hg]
  rfl

private theorem div_diff {f g : Scalar} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (gn : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv gn)

private theorem dir_ratio {f g : Scalar} {x : V} (v : V)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (gn : g x ≠ 0) :
    fderiv ℝ (fun y => f y / g y) x v =
      (g x * fderiv ℝ f x v - f x * fderiv ℝ g x v) / (g x)^2 := by
  have near : (fun y => (f y / g y)*g y) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne gn] with y hy using div_mul_cancel₀ _ hy
  have eqn := DFunLike.congr_fun (near.fderiv_eq (𝕜 := ℝ)) v
  change fderiv ℝ (fun y => (f y / g y)*g y) x v = _ at eqn
  rw [dir_mul v (div_diff hf hg gn) hg] at eqn
  field_simp [gn] at eqn ⊢
  linarith

private theorem shear_deriv {B : Field} {x : V} (hb : ContDiffAt ℝ ∞ B x)
    (hp : 0 < strength B x) (dn : delta B x ≠ 0)
    (dh : fderiv ℝ (strength B) x (B x) = 0)
    (dd : fderiv ℝ (delta B) x (B x) = 0)
    (pn : (grad (strength B) x ⬝ᵥ grad (strength B) x) ≠ 0) :
    let M : Scalar := fun y => grad (strength B) y ⬝ᵥ grad (alongB B) y
    let P : Scalar := fun y => grad (strength B) y ⬝ᵥ grad (strength B) y
    fderiv ℝ (magneticAxisShear B) x (B x) =
      (-4 * strength B x ^2 * cartLength (B x) / delta B x) *
      ((P x * fderiv ℝ M x (B x) - M x * fderiv ℝ P x (B x)) / P x ^ 2) := by
  intro M P
  let A := fun y => -4 * strength B y ^2 * cartLength (B y)
  let C := fun y => A y / delta B y
  have regular := data_smooth hb
  have hs := regular.1.differentiableAt (by simp)
  have ds := regular.2.2.2.2.differentiableAt (by simp)
  have gder {f : Scalar} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (grad f) x :=
    coordGradient.differentiableAt.comp x ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have gs := gder regular.1
  have js := gder regular.2.1
  have ms : DifferentiableAt ℝ M x := (dotCLM.differentiableAt.comp x gs).clm_apply js
  have ps : DifferentiableAt ℝ P x := (dotCLM.differentiableAt.comp x gs).clm_apply gs
  have qder := hs.hasFDerivAt.sqrt hp.ne'
  have a0 := (((hs.hasFDerivAt.mul hs.hasFDerivAt).const_mul (-4)).mul qder)
  have af : (fun y => -4 * (strength B y * strength B y) * √(strength B y)) = A := by
    funext y
    simp only [A,pow_two]
    rfl
  rw [af] at a0
  have da : fderiv ℝ A x (B x) = 0 := by
    rw [a0.fderiv]
    simp [dh]
  have cs : DifferentiableAt ℝ C x := div_diff a0.differentiableAt ds dn
  have dc : fderiv ℝ C x (B x) = 0 := by rw [dir_ratio _ a0.differentiableAt ds dn, da,dd]; ring
  have fun_eq : magneticAxisShear B = fun y => C y * (M y / P y) := funext (shear_as_ratio B)
  rw [fun_eq,dir_mul _ cs (div_diff ms ps pn),dc,dir_ratio _ ms ps pn]
  ring


private theorem shear_scalar (h D η P M T q N W U L C : ℝ) (hn : h ≠ 0)
    (pn : P ≠ 0) (dn : D ≠ 0) (qn : q ≠ 0) (qs : q^2 = h)
    (gram : h*(P*T - M^2) = D^2)
    (transp : h*W = h*(P*T + η*P^2 - 2*M^2) - D*(U+L))
    (tor : N = D-U) (cur : P*C = L-U) :
    2*(N/(h*P)) = C/h - (-D/(4*h^3))/(P/(4*h^2)) -
      (P/(4*h^2))*(4*h^2*η/D + (-D/(4*h^3))*
        ((-4*h^2*q/D)*(M/P))^2 +
        ((-4*h^2*q/D)*(W/P^2))/q) := by
  have simplify :
      (P/(4*h^2))*(4*h^2*η/D + (-D/(4*h^3))*
          ((-4*h^2*q/D)*(M/P))^2 + ((-4*h^2*q/D)*(W/P^2))/q) =
        η*P/D - M^2/(D*P) - W/(D*P) := by
    simp only [mul_pow,div_pow,qs]
    field_simp [hn,dn,pn,qn]
    ring
  rw [simplify,tor]
  have numerator : 2*(D-U)*D = C*D*P + D^2 - η*P^2*h + M^2*h + W*h := by
    linear_combination -D*cur - gram - transp
  calc
    _ = (2*(D-U)*D)/(h*P*D) := by field_simp [hn,pn,dn]; ring
    _ = _ := by rw [numerator]; field_simp [hn,pn,dn]; ring

private theorem transport_pair {B : Field} {x : V} {η : ℝ} (hb : ContDiffAt ℝ ∞ B x)
    (hz : fderiv ℝ (secondAlong B) x = η • fderiv ℝ (strength B) x)
    (bg : B x ⬝ᵥ grad (strength B) x = 0) (bj : B x ⬝ᵥ grad (alongB B) x = 0) :
    let G := grad (strength B)
    let J := grad (alongB B)
    let g := G x
    let j := J x
    let h := strength B x
    let Z := B x ×₃ g
    let D := Z ⬝ᵥ j
    let M : Scalar := fun y => G y ⬝ᵥ J y
    let P : Scalar := fun y => G y ⬝ᵥ G y
    let L := fderiv ℝ B x
    let W := P x * fderiv ℝ M x (B x) - M x * fderiv ℝ P x (B x)
    h*W = h*(P x*(j ⬝ᵥ j) + η*P x^2 - 2*M x^2) - D*((g ⬝ᵥ L Z)+(Z ⬝ᵥ L g)) ∧
      Z ⬝ᵥ fderiv ℝ G x (B x) = D - g ⬝ᵥ L Z := by
  intro G J g j h Z D M P L W
  obtain ⟨hs,js,_⟩ := data_smooth hb
  have reg {f : Scalar} (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (grad f) x :=
    coordGradient.differentiableAt.comp x ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have gs := reg hs
  have ds := reg js
  have db := hb.differentiableAt (by simp)
  have tg (v : V) : fderiv ℝ G x (B x) ⬝ᵥ v = v ⬝ᵥ j - g ⬝ᵥ L v := by
    rw [transported_gradient hs db]
    exact congrArg₂ (· - ·) (eval_grad (alongB B) x v).symm
      ((eval_grad (strength B) x (L v)).symm.trans (dotProduct_comm ..))
  have tj (v : V) : fderiv ℝ J x (B x) ⬝ᵥ v = η*(v ⬝ᵥ g) - j ⬝ᵥ L v := by
    rw [transported_gradient js db]
    change fderiv ℝ (secondAlong B) x v - _ = _
    rw [hz]
    exact congrArg₂ (· - ·) (congrArg (η*·) (eval_grad (strength B) x v).symm)
      ((eval_grad (alongB B) x (L v)).symm.trans (dotProduct_comm ..))
  refine ⟨?_,(dotProduct_comm ..).trans (tg Z)⟩
  have split : (h*P x) • j = (h*M x) • g + D • Z := normal_plane_expansion bg bj
  have s1 := congrArg (fun v : V => g ⬝ᵥ L v) split
  have s2 := congrArg (fun v : V => v ⬝ᵥ L g) split
  simp only [map_smul,map_add,dotProduct_smul,dotProduct_add,smul_dotProduct,add_dotProduct,smul_eq_mul] at s1 s2
  have dm : fderiv ℝ M x (B x) = j ⬝ᵥ j - g ⬝ᵥ L j + (η*P x-j ⬝ᵥ L g) := by
    exact (dot_derivative gs ds _).trans (congrArg₂ (· + ·) (tg j) ((dotProduct_comm _ _).trans (tj g)))
  have dp : fderiv ℝ P x (B x) = 2*(M x-g ⬝ᵥ L g) := by
    exact (dot_derivative gs gs _).trans ((congrArg₂ (· + ·) (tg g)
      ((dotProduct_comm _ _).trans (tg g))).trans (two_mul _).symm)
  dsimp only [W]
  rw [dm,dp]
  linear_combination -s1 - s2


/-- On the entire critical axis of a full input, the curvature, signed torsion,
oriented arclength derivative of the shear, parallel current, and both normalized
quadratic flux coefficients satisfy the first-order Riccati equation. -/
theorem strongQS_axis_shear_riccati {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ h D η lam : ℝ, 0 < h ∧ D ≠ 0 ∧ η < 0 ∧
      ∀ x ∈ closure Ω, grad ψ x = 0 →
        strength B x = h ∧ delta B x = D ∧
        fderiv ℝ (secondAlong B) x = η • fderiv ℝ (strength B) x ∧
        (B x ⬝ᵥ curl (fieldJet B x)) / h = lam ∧
        let g := grad (strength B) x
        let k := cartLength g / (2*h)
        let τ := ((B x ×₃ g) ⬝ᵥ fderiv ℝ (grad (strength B)) x (B x)) / (h*(g ⬝ᵥ g))
        let S := magneticAxisShear B x
        let Ds := fderiv ℝ (magneticAxisShear B) x (B x) / cartLength (B x)
        let a := -D/(4*h^3)
        let b := 4*h^2*η/D
        2*τ = lam - a/k^2 - k^2*(b+a*S^2+Ds) := by
  obtain ⟨h,D,η,hp,dn,en,_,data⟩ := strongQS_axis_quadratic_profiles ho he hq
  obtain ⟨c,lam,cn,all⟩ := axis_uniform_energy_hessian ho he hq
  refine ⟨h,D,η,lam,hp,dn,en,?_⟩
  intro x hx axis
  obtain ⟨hs,ds,restore,_⟩ := data x hx axis
  obtain ⟨upar,curlpar,_⟩ := all x hx axis
  have curlval : (B x ⬝ᵥ curl (fieldJet B x)) / h = lam := by
    change (B x ⬝ᵥ QSR.Current.current B x)/h = _
    rw [curlpar,dotProduct_smul,smul_eq_mul,show B x ⬝ᵥ B x = h from hs,mul_div_cancel_right₀ _ hp.ne']
  refine ⟨hs,ds,restore,curlval,?_⟩
  let g := grad (strength B) x
  let j := grad (alongB B) x
  let Z := B x ×₃ g
  let M : Scalar := fun y => grad (strength B) y ⬝ᵥ grad (alongB B) y
  let P : Scalar := fun y => grad (strength B) y ⬝ᵥ grad (strength B) y
  let L := fderiv ℝ B x
  let W := P x * fderiv ℝ M x (B x) - M x * fderiv ℝ P x (B x)
  let q := cartLength (B x)
  have sq : q^2 = h := (len_sq _).trans hs
  have qn : q ≠ 0 := fun zero => hp.ne' (by simpa [zero] using sq.symm)
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  have inside := hin ((crit x hx).mp axis)
  obtain ⟨dh,dj,_⟩ := QSR.GermFlux.axis_observations ho he hq inside axis
  have dd := (generator_invariants ho he hq inside).2.2.2
  rw [upar,map_smul] at dd
  have dd0 := (mul_eq_zero.mp dd).resolve_left cn
  have bg : B x ⬝ᵥ g = 0 := (eval_grad _ _ _).trans dh
  have bj : B x ⬝ᵥ j = 0 := (eval_grad _ _ _).trans dj
  have cross : Z ⬝ᵥ j = D := (dotProduct_comm ..).trans ((triple_product_permutation _ _ _).trans ds)
  have gn : g ≠ 0 := fun zero => dn (by simpa [Z,zero] using cross.symm)
  have pn : P x ≠ 0 := dotProduct_self_eq_zero.not.mpr gn
  have split : (h*P x) • j = (h*M x) • g + D • Z := by
    rw [← hs,← cross]
    exact normal_plane_expansion bg bj
  have gram : h*(P x*(j ⬝ᵥ j)-M x^2)=D^2 := by
    have e := congrArg (fun v : V => v ⬝ᵥ j) split
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,cross] at e
    change h*P x*(j ⬝ᵥ j) = h*M x*M x + D*D at e
    linear_combination e
  have hb := smoothAt_of_near he.smoothB hx
  obtain ⟨transp,tor⟩ := transport_pair hb restore bg bj
  change strength B x * W = strength B x * (P x*(j ⬝ᵥ j)+η*P x^2-2*M x^2) -
    (Z ⬝ᵥ j)*((g ⬝ᵥ L Z)+(Z ⬝ᵥ L g)) at transp
  change Z ⬝ᵥ fderiv ℝ (grad (strength B)) x (B x) = Z ⬝ᵥ j - g ⬝ᵥ L Z at tor
  rw [hs,cross] at transp
  rw [cross] at tor
  have eqn := shear_scalar _ _ _ _ _ _ _ _ _ _ _ _ hp.ne' pn dn qn sq gram transp tor
    (curl_readout B x g bg).symm
  have shear : magneticAxisShear B x = (-4*h^2*q/D)*(M x/P x) := by
    rw [shear_as_ratio,hs,ds]
  have dshear := shear_deriv hb (hs ▸ hp) (ds ▸ dn) dh dd0 pn
  change fderiv ℝ (magneticAxisShear B) x (B x) =
    (-4 * strength B x ^2 * q / delta B x) * (W / P x^2) at dshear
  rw [hs,ds] at dshear
  change 2*_ = lam - _ / (cartLength g / (2*h))^2 -
    (cartLength g / (2*h))^2 * (_ + _*(magneticAxisShear B x)^2 +
      fderiv ℝ (magneticAxisShear B) x (B x)/q)
  have ksq : (cartLength g / (2*h))^2 = P x/(4*h^2) := by
    rw [div_pow,len_sq,mul_pow]
    norm_num
    rfl
  rw [ksq,shear,dshear,← curlval]
  exact eqn

/-- The two ordinary-point tests in the Frenet equations measure the symmetric
normal derivative of the original field on its critical axis. -/
theorem strongQS_axis_ordinary_strain {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    let k : Scalar := fun y => cartLength (grad (strength B) y) / (2 * strength B y)
    let g := grad (strength B) x
    let Z := B x ×₃ g
    let h := strength B x
    let q := cartLength (B x)
    let P := g ⬝ᵥ g
    let a := -delta B x / (4*h^3)
    let τ := (Z ⬝ᵥ fderiv ℝ (grad (strength B)) x (B x)) / (h*P)
    let lam := (B x ⬝ᵥ curl (fieldJet B x)) / h
    let L := fderiv ℝ B x
    fderiv ℝ k x (B x) / (q*k x) - a * magneticAxisShear B x = -(g ⬝ᵥ L g)/(q*P) ∧
    τ + a/(k x)^2 - lam/2 = -(Z ⬝ᵥ L g + g ⬝ᵥ L Z)/(2*h*P) := by
  intro k g Z h q P a τ lam L
  let G := grad (strength B)
  let j := grad (alongB B) x
  let energy : Scalar := fun y => G y ⬝ᵥ G y
  let radius : Scalar := fun y => cartLength (G y)
  have dn := strongQS_axis_rank ho he hq hx hz
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  obtain ⟨dh,_,_⟩ := QSR.GermFlux.axis_observations ho he hq (hin ((crit x hx).mp hz)) hz
  have bg : B x ⬝ᵥ g = 0 := (eval_grad _ _ _).trans dh
  have cross : Z ⬝ᵥ j = delta B x :=
    (dotProduct_comm ..).trans (triple_product_permutation _ _ _)
  have gn : g ≠ 0 := fun zero => dn (by simpa [Z,zero] using cross.symm)
  have pn : P ≠ 0 := dotProduct_self_eq_zero.not.mpr gn
  have qs : q^2 = h := len_sq _
  have hn : h ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x hx)
  have qn : q ≠ 0 := fun zero => hn (by simpa [zero] using qs.symm)
  have rs : (radius x)^2 = P := len_sq _
  have rn : radius x ≠ 0 := fun zero => pn (by simpa [zero] using rs.symm)
  have hb := smoothAt_of_near he.smoothB hx
  have hs := (data_smooth hb).1
  have ds := hs.differentiableAt (by simp)
  have gs : DifferentiableAt ℝ G x :=
    coordGradient.differentiableAt.comp x ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have ps : DifferentiableAt ℝ energy x := (dotCLM.differentiableAt.comp x gs).clm_apply gs
  have tg (v : V) : fderiv ℝ G x (B x) ⬝ᵥ v = v ⬝ᵥ j - g ⬝ᵥ L v := by
    rw [transported_gradient hs (hb.differentiableAt (by simp))]
    exact congrArg₂ (· - ·) (eval_grad (alongB B) x v).symm
      ((eval_grad _ _ _).symm.trans (dotProduct_comm ..))
  have de : fderiv ℝ energy x (B x) = 2*(g ⬝ᵥ j - g ⬝ᵥ L g) := by
    exact (dot_derivative gs gs _).trans ((congrArg₂ (· + ·) (tg g)
      ((dotProduct_comm ..).trans (tg g))).trans (two_mul _).symm)
  have dr : fderiv ℝ radius x (B x) = (1 / (2*radius x)) * (2*(g ⬝ᵥ j - g ⬝ᵥ L g)) := by
    change fderiv ℝ (fun y => √(energy y)) x (B x) = _
    rw [(ps.hasFDerivAt.sqrt pn).fderiv, ← de]
    rfl
  have twice := ds.hasFDerivAt.const_mul 2
  have dz : fderiv ℝ (fun y => 2*strength B y) x (B x) = 0 := by
    rw [twice.fderiv]
    change 2 * fderiv ℝ (strength B) x (B x) = 0
    change 2 * alongB B x = 0
    rw [dh,mul_zero]
  have dk : fderiv ℝ k x (B x) / (q*k x) = (g ⬝ᵥ j - g ⬝ᵥ L g)/(q*P) := by
    change fderiv ℝ (fun y => radius y / (2*strength B y)) x (B x) / (q*(radius x/(2*h))) = _
    have diffRadius : DifferentiableAt ℝ radius x := ps.sqrt pn
    rw [dir_ratio _ diffRadius twice.differentiableAt (mul_ne_zero (by norm_num) hn), dr,dz,← rs]
    change ((2*h * _ - _*0)/(2*h)^2)/(q*(radius x/(2*h))) = _
    field_simp [qn,hn,rn]
    ring
  have ash : a * magneticAxisShear B x = (g ⬝ᵥ j)/(q*P) := by
    rw [shear_as_ratio]
    change (-delta B x/(4*h^3))*((-4*h^2*q/delta B x)*((g ⬝ᵥ j)/P)) = _
    rw [← qs]
    field_simp [dn,qn,pn]
    ring
  refine ⟨?_,?_⟩
  · rw [dk,ash]; ring
  · have t := (dotProduct_comm Z _).trans (tg Z)
    rw [cross] at t
    have c : Z ⬝ᵥ L g - g ⬝ᵥ L Z = P*(B x ⬝ᵥ curl (fieldJet B x)) := curl_readout B x g bg
    have current : B x ⬝ᵥ curl (fieldJet B x) = (Z ⬝ᵥ L g - g ⬝ᵥ L Z)/P :=
      (eq_div_iff pn).mpr ((mul_comm ..).trans c.symm)
    have ks : (k x)^2 = P/(4*h^2) := by
      change (radius x/(2*h))^2 = _
      rw [div_pow,rs,mul_pow]
      norm_num
    change (Z ⬝ᵥ fderiv ℝ G x (B x))/(h*P) + (-delta B x/(4*h^3))/(k x)^2 -
      ((B x ⬝ᵥ curl (fieldJet B x))/h)/2 = _
    rw [t,ks,current]
    field_simp [hn,pn]
    ring

#print axioms strongQS_axis_ordinary_strain

#print axioms strongQS_axis_shear_riccati
end QSR.Target
