import QSR.Release2.base.t1_product_multiplier
import QSR.Release2.base.t1_flat_model_layers

/-! Transfer of the physically weighted Cartesian Hessian to the logarithmically
shifted phase by applying the unshifted theorem to sqrt(1+A*r) times the test. -/
noncomputable section
namespace T1PhysicalMode
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1RadialHessian T1FlatModelLayers MeasureTheory Set Filter Matrix
open scoped ContDiff Topology
open private physical_slope_sector from QSR.Release2.base.t1_flat_model_layers
open private length_sq length_cont from QSR.TokamakRadialPhase
open private coord_le mu_smooth from QSR.Release2.base.t1_radial_hessian
open private grad_off lap_off dot_cont radial_sum_smooth from QSR.Release2.base.t1_shifted_spatial
open private grad_smooth from QSR.Release2.base.t1_flat_gradient
open private laplacian_smooth from QSR.Release2.base.t1_projection_strong
open private smooth_d trace_of_smooth partial_germ_zero from QSR.TokamakHessianEnergy

private theorem gradient_length (sh : Bool) (m : ℕ) {A : ℝ} (amp : 0≤A) {o x : V} (hr : 0<rdist o x) :
    let s := slope sh m A (time o x)-1
    grad (phi sh m A o) x ⬝ᵥ grad (phi sh m A o) x = s^2/(rdist o x)^2 := by
  intro s
  rw [(phi_properties sh m amp hr).2]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← length_sq]
  change (-s/(rdist o x)^2)*((-s/(rdist o x)^2)*(rdist o x)^2) = _
  field_simp [hr.ne']; ring

private theorem exp_split (n : ℕ) {A : ℝ} (amp : 0≤A) {o x : V} (hr : 0<rdist o x) :
    Real.exp (phi true (n+1) A o x) =
      Real.exp (radialPhase ((n:ℝ)+1/4) A o x)*bSpace A o x := by
  let r := rdist o x
  have pos : 0<1+A*r := by change 0<r at hr; positivity
  have ph : phi true (n+1) A o x = radialPhase ((n:ℝ)+1/4) A o x + Real.log (1+A*r)/2 := by
    simp only [phi,phase,K,if_true,Nat.cast_add,Nat.cast_one,h,time,neg_neg,Real.exp_log hr]
    dsimp only [radialPhase,r,rdist]
    ring
  rw [ph,Real.exp_add,Real.exp_half,Real.exp_log pos]
  rfl

private theorem scaled_square {z e v B : ℝ} (bound : |z| ≤ B) :
    (e*(z*v))^2 ≤ (e*(B*v))^2 := by
  have sq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans bound)).mpr bound
  rw [sq_abs] at sq
  nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg (e*v))]

private theorem shifted_correction {n : ℕ} (large : 3≤n) {A R : ℝ} (amp : 0≤A) (cap : A*R≤(n:ℝ)/4)
    {o x : V} (hr : 0<rdist o x) (small : rdist o x<R) (u : Scalar) (i j : Fin 3) :
    let φ := phi true (n+1) A o
    let μ := radialSum 1 A o
    let e := Real.exp (φ x)
    let e₀ := Real.exp (radialPhase ((n:ℝ)+1/4) A o x)
    let Z := μ x*(grad φ x ⬝ᵥ grad φ x)*(e*u x)^2
    let G := μ x*e^2*(grad u x ⬝ᵥ grad u x)
    (e₀*weightCorrection (bSpace A o) u i j x)^2 ≤ 27*Z+6*G := by
  intro φ μ e e₀ Z G
  let r := rdist o x
  let b := bSpace A o x
  let s := slope true (n+1) A (time o x)-1
  let h := A*r
  have nn : 0≤h := mul_nonneg amp hr.le
  have hs : 1≤s := (model_support_slopes true large (le_refl (n+1)) amp cap hr small).2.1
  have sqs : 1≤s^2 := by nlinarith only [hs,sq_nonneg (s-1)]
  have gain : 1≤(1+h)*s^2 := by nlinarith only [sqs,mul_nonneg nn (sq_nonneg s)]
  have ee : e₀*b=e := (exp_split n amp hr).symm
  have z : (e₀*((3*b/r^2)*u x))^2 ≤ 9*Z := by
    change _ ≤ 9*((1+h)/r^2*(grad φ x ⬝ᵥ grad φ x)*(e*u x)^2)
    rw [gradient_length true (n+1) amp hr]
    change _ ≤ 9*((1+h)/r^2*(s^2/r^2)*(e*u x)^2)
    have cmp := mul_le_mul_of_nonneg_right gain (sq_nonneg (e*u x/r^2))
    rw [← ee] at cmp ⊢
    simp only [div_eq_mul_inv,← inv_pow,mul_pow] at cmp ⊢
    nlinarith only [cmp]
  have g (i : Fin 3) : (e₀*(b/r*cartesianPartial i u x))^2 ≤ G := by
    have cc := (sq_le_sq₀ (abs_nonneg (grad u x i)) (Real.sqrt_nonneg _)).mpr (coord_le (grad u x) i)
    change |grad u x i|^2 ≤ (cartLength (grad u x))^2 at cc
    rw [sq_abs,length_sq] at cc
    change (cartesianPartial i u x)^2 ≤ grad u x ⬝ᵥ grad u x at cc
    have norm := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin 3) _ => mul_self_nonneg (grad u x i))
    change 0 ≤ grad u x ⬝ᵥ grad u x at norm
    have dom : (cartesianPartial i u x)^2 ≤ (1+h)*(grad u x ⬝ᵥ grad u x) := by
      nlinarith only [cc,mul_nonneg nn norm]
    have cmp := mul_le_mul_of_nonneg_right dom (sq_nonneg (e/r))
    change _ ≤ (1+h)/r^2*e^2*(grad u x ⬝ᵥ grad u x)
    rw [← ee] at cmp ⊢
    simp only [div_eq_mul_inv,← inv_pow,mul_pow] at cmp ⊢
    nlinarith only [cmp]
  obtain ⟨di,dij⟩ := multiplier_derivative_bounds amp hr i j
  have dj := (multiplier_derivative_bounds amp hr j i).1
  have a := (scaled_square (e:=e₀) (v:=u x) dij).trans z
  have bnd := (scaled_square (e:=e₀) (v:=cartesianPartial i u x) dj).trans (g i)
  have c := (scaled_square (e:=e₀) (v:=cartesianPartial j u x) di).trans (g j)
  let x₀ := e₀*(second i j (bSpace A o) x * u x)
  let x₁ := e₀*(cartesianPartial j (bSpace A o) x * cartesianPartial i u x)
  let x₂ := e₀*(cartesianPartial i (bSpace A o) x * cartesianPartial j u x)
  have comb : (x₀+x₁+x₂)^2 ≤ 3*(x₀^2+x₁^2+x₂^2) := by
    nlinarith only [sq_nonneg (x₀-x₁),sq_nonneg (x₁-x₂),sq_nonneg (x₂-x₀)]
  change x₀^2≤9*Z at a
  change x₁^2≤G at bnd
  change x₂^2≤G at c
  rw [show e₀*weightCorrection (bSpace A o) u i j x=x₀+x₁+x₂ by
    dsimp [weightCorrection,coefficientTerms,x₀,x₁,x₂,second]; ring]
  linarith

private theorem second_off {u : Scalar} {x : V} (hx : x ∉ tsupport u) (i j : Fin 3) : second i j u x=0 :=
  (partial_germ_zero (partial_germ_zero (not_mem_tsupport_iff_eventuallyEq.mp hx) j) i).self_of_nhds

/-- Shifted Cartesian Hessian estimate on the original punctured test. The
slope used in κ is that of the neighbouring integral (ordinary) phase. -/
theorem shifted_cartesian_hessian {n : ℕ} (large : 3≤n) {A R : ℝ} (amp : 0≤A) (rp : 0<R)
    (cap : A*R≤(n:ℝ)/4) {u : Scalar} {o : V} (test : TokamakPuncturedTest o R u) :
    let K := radialKappa ((n:ℝ)+1/4) A o
    let φ := phi true (n+1) A o
    (∫ x, ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j u x))^2) ≤
      300000000000*(∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2) := by
  intro K φ
  let μ := radialSum 1 A o
  let e := fun x => Real.exp (φ x)
  let φ₀ := radialPhase ((n:ℝ)+1/4) A o
  let e₀ := fun x => Real.exp (φ₀ x)
  let b := bSpace A o
  let v := fun x => b x*u x
  let Z := fun x => μ x*(grad φ x ⬝ᵥ grad φ x)*(e x*u x)^2
  let G := fun x => μ x*(e x)^2*(grad u x ⬝ᵥ grad u x)
  let T := fun x => 27*Z x+6*G x
  let c := fun i j x => e₀ x*weightCorrection b u i j x
  let f := fun x => e x*tokamakLaplacian u x
  let f₀ := fun x => e₀ x*tokamakLaplacian v x
  let V₂ := fun i j x => e₀ x*second i j v x
  let U₂ := fun i j x => e x*second i j u x
  let J₀ := fun x => ∑ i, ∑ j, (K x*V₂ i j x)^2
  let J := fun x => ∑ i, ∑ j, (K x*U₂ i j x)^2
  have pos (x) (hx : x ∈ tsupport u) : 0<rdist o x := (test.2.2 hx).1
  have bu (x) (hx : x ∈ tsupport u) : ContDiffAt ℝ ∞ b x := b_smooth amp (pos x hx)
  have hv := multiply_punctured_test test bu
  have tv : TokamakPuncturedTest o R v := hv.1
  have sub : tsupport v ⊆ tsupport u := hv.2
  have sp (x) (hx : x ∈ tsupport u) : ContDiffAt ℝ ∞ φ x := (phi_properties true (n+1) amp (pos x hx)).1
  have sm (x) (hx : x ∈ tsupport u) : ContDiffAt ℝ ∞ μ x := radial_sum_smooth (pos x hx)
  have zi : Integrable Z := supported_integrable test.2.1 (fun x hx =>
    ((sm x hx).continuousAt.mul (dot_cont (grad_smooth (sp x hx)).continuousAt)).mul
      ((((sp x hx).exp.mul test.1.contDiffAt).pow 2).continuousAt))
    (fun x hx => by simp [Z,image_eq_zero_of_nmem_tsupport hx])
  have gi : Integrable G := supported_integrable test.2.1 (fun x hx =>
    ((sm x hx).continuousAt.mul (((sp x hx).exp.pow 2).continuousAt)).mul (dot_cont (grad_smooth test.1.contDiffAt).continuousAt))
    (fun x hx => by simp [G,grad_off hx])
  have ti : Integrable T := (zi.const_mul 27).add (gi.const_mul 6)
  have ti_eq : (∫ x, T x)=27*(∫ x,Z x)+6*(∫ x,G x) := by
    change (∫ x, 27*Z x+6*G x)=_
    rw [integral_add (zi.const_mul 27) (gi.const_mul 6),integral_const_mul,integral_const_mul]
  have fi : Integrable (fun x => (f x)^2) := supported_integrable test.2.1
    (fun x hx => ((sp x hx).exp.continuousAt.mul (laplacian_smooth test.1).continuous.continuousAt).pow 2)
    (fun x hx => by simp [f,lap_off hx])
  have cs (x) (hx : x ∈ tsupport u) (i j) : (c i j x)^2≤T x :=
    shifted_correction large amp cap (pos x hx) (test.2.2 hx).2 u i j
  have tn (x) : 0≤T x := by
    by_cases hx : x∈tsupport u
    · exact (sq_nonneg _).trans (cs x hx 0 0)
    simp [T,Z,G,grad_off hx,image_eq_zero_of_nmem_tsupport hx]
  have eqn (x) (hx : x∈tsupport u) (i j) : V₂ i j x = U₂ i j x+c i j x := by
    dsimp only [V₂,U₂,v,c]
    rw [weighted_second_product test.1 bu,show e x=e₀ x*b x from exp_split n amp (pos x hx)]
    ring
  have trace (x) (hx : x∈tsupport u) : f₀ x=f x+∑ i, c i i x := by
    have tr₀ : f₀ x=∑ i, V₂ i i x := by
      dsimp only [f₀,V₂]; rw [← Finset.mul_sum,trace_of_smooth tv.1]
    have tr : f x=∑ i, U₂ i i x := by
      dsimp only [f,U₂]; rw [← Finset.mul_sum,trace_of_smooth test.1]
    rw [tr₀,tr,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => eqn x hx i i
  have fbound : (∫ x, (f₀ x)^2) ≤ 2*(∫ x,(f x)^2)+18*(∫ x,T x) := by
    rw [← integral_const_mul,← integral_const_mul,←integral_add (fi.const_mul 2) (ti.const_mul 18)]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((fi.const_mul 2).add (ti.const_mul 18))
    apply ae_of_all
    intro x
    by_cases hx : x∈tsupport u
    · simp only [Pi.add_apply,trace x hx,Fin.sum_univ_three]
      let a:=c 0 0 x
      let d:=c 1 1 x
      let q:=c 2 2 x
      have sumsq : (a+d+q)^2≤3*(a^2+d^2+q^2) := by
        nlinarith only [sq_nonneg (a-d),sq_nonneg (d-q),sq_nonneg (q-a)]
      have diag : (a+d+q)^2≤9*T x := by
        linarith only [sumsq,show a^2≤T x from cs x hx 0 0,show d^2≤T x from cs x hx 1 1,show q^2≤T x from cs x hx 2 2]
      change (f x+(a+d+q))^2 ≤ _
      nlinarith only [diag,sq_nonneg (f x-(a+d+q))]
    · change (e₀ x*tokamakLaplacian v x)^2 ≤ 2*(f x)^2+18*T x
      rw [lap_off (fun h => hx (sub h)),mul_zero]
      linarith only [sq_nonneg (f x),tn x]
  have base (x) (hx : x∈tsupport u) := physical_slope_sector large amp cap test hx
  have ki (x) (hx : x∈tsupport u) : (K x)^2≤2 := by
    obtain ⟨_,hh,hs,smaller⟩ := base x hx
    let h := A*rdist o x
    let s := (n:ℝ)+1/4-h
    change 0≤h at hh
    change 1≤s at hs
    change h≤s at smaller
    change (Real.sqrt (1+h)/s)^2≤2
    rw [div_pow,Real.sq_sqrt (by linarith)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<s))).mpr
    nlinarith only [hs,smaller,sq_nonneg (s-1)]
  have j0i : Integrable J₀ := by
    apply supported_integrable test.2.1
    · intro x hx
      obtain ⟨hr,hh,hs,_⟩ := base x hx
      have kc : ContinuousAt K x := (radial_kappa_smooth hr (by linarith) (by linarith)).continuousAt
      have ec : ContinuousAt e₀ x := (radial_phase_smooth _ _ _ _ hr).exp.continuousAt
      have entry (i j : Fin 3) : ContinuousAt (fun y => (K y*V₂ i j y)^2) x :=
        (kc.mul (ec.mul (smooth_d (smooth_d tv.1 j) i).continuous.continuousAt)).pow 2
      dsimp only [J₀]
      simp only [Fin.sum_univ_three]
      exact (((entry 0 0).add (entry 0 1)).add (entry 0 2)).add
        (((entry 1 0).add (entry 1 1)).add (entry 1 2)) |>.add (((entry 2 0).add (entry 2 1)).add (entry 2 2))
    · intro x hx
      simp [J₀,V₂,second_off (fun h => hx (sub h))]
  have jbound : (∫ x, J x) ≤ 2*(∫ x,J₀ x)+36*(∫ x,T x) := by
    rw [← integral_const_mul,← integral_const_mul,←integral_add (j0i.const_mul 2) (ti.const_mul 36)]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((j0i.const_mul 2).add (ti.const_mul 36))
    apply ae_of_all
    intro x
    by_cases hx : x∈tsupport u
    · have entry (i j : Fin 3) : (K x*U₂ i j x)^2 ≤ 2*(K x*V₂ i j x)^2+4*T x := by
        let v' := V₂ i j x
        let c' := c i j x
        have eq : U₂ i j x=v'-c' := by linarith only [show v'=U₂ i j x+c' from eqn x hx i j]
        have cb : (K x)^2*c'^2≤2*T x := mul_le_mul (ki x hx) (cs x hx i j) (sq_nonneg c') (by norm_num)
        rw [eq]
        change (K x*(v'-c'))^2≤2*(K x*v')^2+4*T x
        nlinarith only [cb,sq_nonneg (K x*(v'+c'))]
      have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
        Finset.sum_le_sum (s:=Finset.univ) fun j _ => entry i j
      simp only [J,J₀,Pi.add_apply,Fin.sum_univ_three] at all ⊢
      linarith only [all]
    · simp only [J,U₂,second_off hx,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,Pi.add_apply]
      exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (by norm_num) (tn x))
  have basic := (unshifted_cartesian_layers large amp rp cap tv).2.2
  change (∫ x,J₀ x) ≤ 3375618*(∫ x,(f₀ x)^2) at basic
  have gg := physical_flat_gradient true large (le_refl (n+1)) amp rp cap test
  change (∫ x,Z x) ≤16*(∫ x,(f x)^2) ∧ (∫ x,G x)≤193*(∫ x,(f x)^2) at gg
  change (∫ x,J x) ≤ 300000000000*(∫ x,(f x)^2)
  linarith only [jbound,basic,fbound,ti_eq,gg.1,gg.2,integral_nonneg (μ:=volume) (fun x => sq_nonneg (f x))]

#print axioms shifted_cartesian_hessian
end T1PhysicalMode
