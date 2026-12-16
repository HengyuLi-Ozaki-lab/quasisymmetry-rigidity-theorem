import QSR.RotationVariation

/-! Rotation covariance of the actual Euclidean curl and the corrected current equation. -/
noncomputable section
namespace QSR.RotationCurl

open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.Current
open Matrix Set Filter
open scoped ContDiff Topology

private theorem rot_d (a o x : V) : HasFDerivAt (K a o) (crossCLM a) x :=
  (crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)

private theorem var_eq (a o : V) (F : Field) (x : V) :
    variation (K a o) F x = fderiv ℝ F x (K a o x) - a ×₃ F x := by
  rw [variation, (rot_d a o x).fderiv]
  rfl

private theorem var_diff {B : Field} {x : V} (hb : ContDiffAt ℝ 2 B x) (a o : V) :
    DifferentiableAt ℝ (variation (K a o) B) x := by
  have hd := (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  rw [show variation (K a o) B = fun y => fderiv ℝ B y (K a o y) - crossCLM a (B y)
    from funext (var_eq a o B)]
  exact (hd.clm_apply (rot_d a o x).differentiableAt).sub
    ((crossCLM a).differentiableAt.comp x (hb.differentiableAt one_le_two))

private theorem derivative_var {B : Field} {x : V} (hb : ContDiffAt ℝ 2 B x) (a o v : V) :
    fderiv ℝ (variation (K a o) B) x v = fderiv ℝ B x (a ×₃ v) +
      fderiv ℝ (fderiv ℝ B) x (K a o x) v - a ×₃ fderiv ℝ B x v := by
  have hd := (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hK := rot_d a o x
  have hB := hb.differentiableAt one_le_two
  have hC := (crossCLM a).hasFDerivAt.comp x hB.hasFDerivAt
  rw [show variation (K a o) B = fun y => fderiv ℝ B y (K a o y) - (crossCLM a ∘ B) y
    from funext (var_eq a o B)]
  rw [fderiv_sub (hd.clm_apply hK.differentiableAt) hC.differentiableAt,
    fderiv_clm_apply hd hK.differentiableAt, hC.fderiv, hK.fderiv]
  change fderiv ℝ B x (a ×₃ v) + fderiv ℝ (fderiv ℝ B) x v (K a o x) - _ = _
  rw [hb.isSymmSndFDerivAt (by simp) v (K a o x)]
  rfl

private def coordinate (i j : Fin 3) : (V →L[ℝ] V) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ V (basisVec i))

private def curlMap : (V →L[ℝ] V) →L[ℝ] V :=
  ContinuousLinearMap.pi ![coordinate 1 2 - coordinate 2 1, coordinate 2 0 - coordinate 0 2,
    coordinate 0 1 - coordinate 1 0]

private theorem curlMap_apply (T : V →L[ℝ] V) :
    curlMap T = curl (fun i => T (basisVec i)) := by
  funext i
  fin_cases i <;> rfl

private theorem curl_linear (T H : V →L[ℝ] V) (a : V) :
    curl (fun i => T (a ×₃ basisVec i) + H (basisVec i) - a ×₃ T (basisVec i)) =
      curlMap H - a ×₃ curlMap T := by
  have ev (v : V) : T v = v ᵥ* (fun j => T (basisVec j)) := by
    have he := eval_fieldJet (fun z => T z) 0 v
    have hj : fieldJet (fun z => T z) 0 = fun j => T (basisVec j) := by
      funext j
      change fderiv ℝ (fun z => T z) 0 (basisVec j) = _
      rw [T.hasFDerivAt.fderiv]
    simpa [hj, T.hasFDerivAt.fderiv] using he.symm
  simp only [fun i => ev (a ×₃ basisVec i), curlMap_apply]
  funext i
  fin_cases i <;> simp [curl, Matrix.vecMul, dotProduct, cross_apply, Fin.sum_univ_three,
    basisVec, Pi.single_apply] <;> ring

/-- Curl commutes with the infinitesimal rotation of a genuine C² field. -/
theorem curl_variation {B : Field} {x : V} (hb : ContDiffAt ℝ 2 B x) (a o : V) :
    current (variation (K a o) B) x = variation (K a o) (current B) x := by
  have eqC : current B = curlMap ∘ fderiv ℝ B := by
    funext z
    exact (curlMap_apply _).symm
  have hJ := curlMap.hasFDerivAt.comp x
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  rw [var_eq, eqC, hJ.fderiv]
  change curl (fun i => fderiv ℝ (variation (K a o) B) x (basisVec i)) = _
  simp only [derivative_var hb a o]
  exact curl_linear _ _ _

private theorem grad_diff {p : Scalar} {x : V} (hp : ContDiffAt ℝ 2 p x) :
    DifferentiableAt ℝ (grad p) x :=
  coordGradient.differentiableAt.comp x
    ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)

theorem rotation_grad {p : Scalar} {x : V} (hp : ContDiffAt ℝ 2 p x) (a o : V) :
    variation (K a o) (grad p) x = grad (act (K a o) p) x := by
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hg := coordGradient.hasFDerivAt.comp x hd.hasFDerivAt
  have hK := rot_d a o x
  have skew (i : Fin 3) : fderiv ℝ p x (a ×₃ basisVec i) = -(a ×₃ grad p x) i := by
    rw [← eval_grad]
    fin_cases i <;> simp [dotProduct, cross_apply, Fin.sum_univ_three, basisVec, Pi.single_apply] <;> ring
  rw [var_eq]
  funext i
  change fderiv ℝ (coordGradient ∘ fderiv ℝ p) x (K a o x) i - _ =
    fderiv ℝ (fun y => fderiv ℝ p y (K a o y)) x (basisVec i)
  rw [hg.fderiv, fderiv_clm_apply hd hK.differentiableAt, hK.fderiv]
  change fderiv ℝ (fderiv ℝ p) x (K a o x) (basisVec i) - _ =
    fderiv ℝ p x (a ×₃ basisVec i) + fderiv ℝ (fderiv ℝ p) x (basisVec i) (K a o x)
  rw [skew, hp.isSymmSndFDerivAt (by simp) (basisVec i) (K a o x)]
  ring

private theorem variation_smul {f : Scalar} {F : Field} {x : V}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) (a o : V) :
    variation (K a o) (fun y => f y • F y) x =
      act (K a o) f x • F x + f x • variation (K a o) F x := by
  rw [var_eq, var_eq, fderiv_smul hf hF, map_smul]
  change f x • fderiv ℝ F x (K a o x) + act (K a o) f x • F x - _ = _
  module

theorem variation_cross {F G : Field} {x : V}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (a o : V) :
    variation (K a o) (fun y => F y ×₃ G y) x =
    (variation (K a o) F x) ×₃ G x + F x ×₃ (variation (K a o) G x) := by
  rw [var_eq, var_eq, var_eq]
  change fderiv ℝ (fun y => crossCLM (F y) (G y)) x (K a o x) - _ = _
  rw [crossCLM.fderiv_of_bilinear hF hG]
  change F x ×₃ fderiv ℝ G x (K a o x) + fderiv ℝ F x (K a o x) ×₃ G x - _ = _
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem current_smul {f : Scalar} {B : Field} {x : V}
    (hf : DifferentiableAt ℝ f x) (hb : DifferentiableAt ℝ B x) :
    current (fun y => f y • B y) x = grad f x ×₃ B x + f x • current B x := by
  funext i
  fin_cases i <;> simp [current, fieldJet, curl, grad, fderiv_smul hf hb, cross_apply] <;> ring

private theorem variation_add {F G : Field} {x : V}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (a o : V) :
    variation (K a o) (fun y => F y + G y) x =
      variation (K a o) F x + variation (K a o) G x := by
  rw [var_eq, var_eq, var_eq, fderiv_add hF hG, map_add]
  simp only [ContinuousLinearMap.add_apply]
  abel

private theorem current_add {F G : Field} {x : V}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    current (fun y => F y + G y) x = current F x + current G x := by
  funext i
  fin_cases i <;> simp [current, fieldJet, curl, fderiv_add hF hG] <;> ring

private theorem ratio_diff {f h : Scalar} {x : V}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hn : h x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / h y) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hh.inv hn)

private theorem ratio_deriv {f h : Scalar} {x : V}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hn : h x ≠ 0) (v : V) :
    fderiv ℝ (fun y => f y / h y) x v =
      (h x * fderiv ℝ f x v - f x * fderiv ℝ h x v) / h x ^ 2 := by
  let r := fun z => f z / h z
  have hr : DifferentiableAt ℝ r x := ratio_diff hf hh hn
  have prod : (fun y => r y * h y) =ᶠ[𝓝 x] f := by
    filter_upwards [hh.continuousAt.eventually_ne hn] with y hy using div_mul_cancel₀ (f y) hy
  have hp := DFunLike.congr_fun (prod.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_mul hr hh] at hp
  change f x / h x * fderiv ℝ h x v + h x * fderiv ℝ r x v = fderiv ℝ f x v at hp
  change fderiv ℝ r x v = _
  apply (eq_div_iff (pow_ne_zero 2 hn)).mpr
  field_simp [hn] at hp
  linarith only [hp]

private theorem ratio_grad {f h : Scalar} {x : V}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (hn : h x ≠ 0) :
    grad (fun y => f y / h y) x =
      (1/h x^2) • (h x • grad f x - f x • grad h x) := by
  funext i
  change fderiv ℝ (fun y => f y / h y) x (basisVec i) =
    1/h x^2 * (h x * fderiv ℝ f x (basisVec i) - f x * fderiv ℝ h x (basisVec i))
  rw [ratio_deriv hf hh hn]
  ring

/-- The parallel-current coefficient is determined by the physical current and field. -/
def currentRatio (B : Field) (x : V) : ℝ := (current B x ⬝ᵥ B x) / strength B x

private theorem equilibrium_split {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) :
    current B x = currentRatio B x • B x + (1/strength B x) • (B x ×₃ grad p x) := by
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  have ht (b j : V) : b ×₃ (j ×₃ b) = (b ⬝ᵥ b) • j - (j ⬝ᵥ b) • b := by
    funext i
    fin_cases i <;> simp [dotProduct, cross_apply, Fin.sum_univ_three] <;> ring
  rw [← he.force x hx, ht]
  change current B x = ((current B x ⬝ᵥ B x) / strength B x) • B x +
    (1/strength B x) • (strength B x • current B x - (current B x ⬝ᵥ B x) • B x)
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hn]

private theorem cancel_terms (b w P Y H : V) (l z h t y : ℝ) (hn : h ≠ 0) :
    (z • b + l • w + ((-(t/h^2)) • (b ×₃ P) + (1/h) • (w ×₃ P + b ×₃ Y))) +
    (((1/h^2) • (h • Y - y • H)) ×₃ b + (y/h) • (l • b + (1/h) • (b ×₃ P))) =
    l • (w + (y/h) • b) + z • b + (1/h) • ((w + (y/h) • b) ×₃ P)
      - ((t+2*y)/h^2) • (b ×₃ P) + (y/h^2) • (b ×₃ ((2:ℝ) • P + H)) := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.vecHead, Matrix.vecTail] <;> field_simp [hn] <;> ring

/-- The exact curl equation for U follows at every interior equilibrium point. The
coefficient z is the actual rotation derivative of (curl B · B)/h. -/
theorem corrected_curl {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (a o : V) :
    let X := K a o
    let U := corrected X B p
    let h := strength B x
    let y := act X p x
    let s := scalarVariation X B p x
    current U x = currentRatio B x • U x + act X (currentRatio B) x • B x
      + (1/h) • (U x ×₃ grad p x) - (s/h^2) • (B x ×₃ grad p x)
      + (y/h^2) • (B x ×₃ grad (totalPressure p B) x) := by
  let X := K a o
  let W := variation X B
  let h := strength B
  let y := act X p
  let L := currentRatio B
  let invh := fun v => 1 / h v
  let F := fun v => B v ×₃ grad p v
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).of_le h2
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).of_le h2
  have hbd := hb.differentiableAt one_le_two
  have hpd := hp.differentiableAt one_le_two
  have hh : DifferentiableAt ℝ h x := (dotCLM.differentiableAt.comp x hbd).clm_apply hbd
  have hn : h x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  have hinv : DifferentiableAt ℝ invh x := ratio_diff (differentiableAt_const (c := (1:ℝ))) hh hn
  have hy : DifferentiableAt ℝ y x :=
    ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
       (rot_d a o x).differentiableAt
  have hL : DifferentiableAt ℝ L x :=
    ratio_diff ((dotCLM.differentiableAt.comp x (current_differentiableAt hb)).clm_apply hbd) hh hn
  have hF : DifferentiableAt ℝ F x := (crossCLM.differentiableAt.comp x hbd).clm_apply (grad_diff hp)
  have split : current B =ᶠ[𝓝 x] fun v => L v • B v + invh v • F v := by
    filter_upwards [ho.isOpen.mem_nhds hx] with v hv using equilibrium_split he hv
  have hc : variation X (current B) x = variation X (fun v => L v • B v + invh v • F v) x := by
    unfold variation
    rw [split.fderiv_eq, split.self_of_nhds]
  have hr : act X invh x = -(act X h x / h x ^ 2) := by
    change fderiv ℝ (fun v => (1:ℝ) / h v) x (X x) = _
    rw [ratio_deriv (differentiableAt_const (c := (1:ℝ))) hh hn, fderiv_const]
    simp [act, neg_div]
  have hw : current W x = act X L x • B x + L x • W x +
      ((-(act X h x / h x^2)) • F x + invh x • (W x ×₃ grad p x + B x ×₃ grad y x)) := by
    calc
      current W x = variation X (current B) x := curl_variation hb a o
      _ = _ := hc.trans (by
        rw [variation_add (hL.smul hbd) (hinv.smul hF), variation_smul hL hbd,
          variation_smul hinv hF, hr]
        change _ + (_ + _ • variation (K a o) (fun v => B v ×₃ grad p v) x) = _
        rw [variation_cross hbd (grad_diff hp), rotation_grad hp])
  have hR : grad (totalPressure p B) x = (2:ℝ) • grad p x + grad h x := by
    funext i
    change fderiv ℝ (fun z => 2 * p z + h z) x (basisVec i) = _
    rw [fderiv_add (hpd.const_mul 2) hh, fderiv_const_mul hpd]
    rfl
  change current (fun v => W v + (y v / h v) • B v) x = _
  rw [current_add (var_diff hb a o) ((ratio_diff hy hh hn).smul hbd), hw,
    current_smul (ratio_diff hy hh hn) hbd, ratio_grad hy hh hn, split.self_of_nhds, hR]
  exact cancel_terms (B x) (W x) (grad p x) (grad y x) (grad h x) (L x) (act X L x)
    (h x) (act X h x) (y x) hn

end QSR.RotationCurl

#print axioms QSR.RotationCurl.curl_variation
#print axioms QSR.RotationCurl.corrected_curl
