import QSR.Release2.ma.t2_interface_common_weight

/-! Absorbing the two physical derivative losses of the regular-front system.
The estimates below refer to squared Cartesian energies on one patch. -/
noncomputable section
namespace QSR.TokamakInterfaceWeight
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.RotationVariation
open T1ProductAssembly T1SecondOrderNorms MeasureTheory Filter Set Finset
open scoped Topology ContDiff
open private coord_zero coord_cont from QSR.Release2.base.t1_second_order_norms
open private integrable_test from QSR.Release2.base.t1_flat_model_layers
open private lap_zero from QSR.Release2.base.t1_flat_model_layers

/-- Algebra of the coupled estimates. E is the sum of the three squared
elliptic layers, V is the squared transport mass and F the squared remainder. -/
theorem absorb_system {A τ L J E V F : ℝ} (one : 1≤A) (large : 16*A^2≤τ)
    (ln : 0≤L) (en : 0≤E) (vn : 0≤V) (fn : 0≤F)
    (low : τ*L≤E) (allD : J≤τ*E)
    (ell : E≤A*(L+V+F)) (tra : τ^2*V≤A*(J+V+F)) :
    E+4*A*V≤4*A*F := by
  have ap : 0<A := lt_of_lt_of_le zero_lt_one one
  have sq := mul_nonneg ap.le (sub_nonneg.mpr one)
  have τone : 1≤τ := by nlinarith only [one,sq,large]
  have tp : 0<τ := lt_of_lt_of_le zero_lt_one τone
  have e4 := (mul_le_mul_of_nonneg_right (show 4*A≤τ by nlinarith only [large,sq,one]) ln).trans low
  have avf := mul_le_mul_of_nonneg_right τone (add_nonneg vn fn)
  have upper : τ* (τ*V) ≤ τ*(A*(E+V+F)) := calc
    _ = τ^2*V := by ring
    _ ≤ A*(J+V+F) := tra
    _ ≤ A*(τ*E+τ*(V+F)) := mul_le_mul_of_nonneg_left (by linarith only [allD,avf]) ap.le
    _ = _ := by ring
  have transfer := (mul_le_mul_of_nonneg_right large vn).trans ((mul_le_mul_left tp).mp upper)
  have v16 : 16*A*V≤E+V+F := (mul_le_mul_left ap).mp (by nlinarith only [transfer])
  have vA := mul_le_mul_of_nonneg_right one vn
  have fA := mul_le_mul_of_nonneg_right one fn
  nlinarith only [v16,e4,ell,vA,fA,en]

/-- Coefficients of the three Cartesian energies in the common Carleman
estimate. This proves the entire second-derivative loss fits the transport gain. -/
private theorem scales {τ x y z : ℝ} (large : 1≤τ) (xn : 0≤x) (yn : 0≤y) (zn : 0≤z) :
    let E := τ^3*x+τ*y+τ⁻¹*z
    τ*(x+y)≤E ∧ x+y+z≤τ*E := by
  intro E
  have tp : 0<τ := zero_lt_one.trans_le large
  have square := mul_le_mul_of_nonneg_left large tp.le
  have cube := mul_le_mul_of_nonneg_left large (sq_nonneg τ)
  have t2 : 1≤τ^2 := by nlinarith only [large,square]
  have τx : τ*x≤τ^3*x := mul_le_mul_of_nonneg_right (by nlinarith only [cube,square]) xn
  have a := mul_le_mul_of_nonneg_right (one_le_pow₀ large (n:=4)) xn
  have b := mul_le_mul_of_nonneg_right t2 yn
  have iz := mul_nonneg (inv_nonneg.mpr tp.le) zn
  dsimp [E]
  constructor
  · nlinarith only [τx,iz]
  · rw [mul_add,mul_add,←mul_assoc τ τ⁻¹, mul_inv_cancel₀ tp.ne',one_mul]
    nlinarith only [a,b]

def weighted (o : V) (R τ : ℝ) (g : Scalar) := ∫ x, (Real.exp (τ*interfacePhase o R x))^2*g x

def layers {n : ℕ} (f : Fin n → Scalar) (j : Fin 3) (x : V) := ∑ i, coordinateSquare j (f i) x
def squares {ι : Type*} [Fintype ι] (f : ι → Scalar) (x : V) := ∑ i, (f i x)^2

private theorem coordinate_pos {u : Scalar} (sf : ContDiff ℝ ∞ u) (j : Fin 3) (x : V) :
    0≤coordinateSquare j u x := by
  have h := frechet_square_le_coordinates sf x j
  linarith only [h,sq_nonneg ‖iteratedFDeriv ℝ j.val u x‖]

private theorem weighted_family {ι : Type*} [Fintype ι] {o : V} {R τ : ℝ} {g : ι → Scalar}
    (integr : ∀ i, Integrable fun x => (Real.exp (τ*interfacePhase o R x))^2*g i x) :
    weighted o R τ (fun x => ∑ i,g i x) = ∑ i,weighted o R τ (g i) := by
  simp only [weighted,mul_sum]
  exact integral_finset_sum _ fun i _ => integr i

private theorem smooth_weighted_integrable {o : V} {R τ : ℝ} (rp : 0<R)
    {f g : Scalar} (cf : HasCompactSupport f) (supp : tsupport f⊆annulus o R)
    (near : ∀ x∈tsupport f, ContinuousAt g x) (off : ∀ x∉tsupport f, g x=0) :
    Integrable fun x => (Real.exp (τ*interfacePhase o R x))^2*g x := by
  apply integrable_test cf
  · intro x hx
    have pos := (lt_trans (by linarith : 0<R/4) (supp hx).1)
    exact ((continuousAt_const.mul (radial_phase_smooth 1 (1/(8*R)) o x pos).continuousAt).rexp.pow 2).mul (near x hx)
  · intro x hx
    simp [off x hx]

/-- Weighted integration and its algebra on the compactly supported
physical densities, including a remainder supported on the cutoff transition. -/
def integrableWeight (o : V) (R τ : ℝ) (g : Scalar) :=
  Integrable (fun x => (Real.exp (τ*interfacePhase o R x))^2*g x)

private theorem wi_add {o : V} {R τ : ℝ} {a b : Scalar} (ha : integrableWeight o R τ a)
    (hb : integrableWeight o R τ b) : integrableWeight o R τ (fun x => a x+b x) := by
  simpa only [integrableWeight,mul_add] using ha.add hb

private theorem wi_scale {o : V} {R τ c : ℝ} {a : Scalar} (ha : integrableWeight o R τ a) :
    integrableWeight o R τ (fun x => c*a x) := by
  simpa only [integrableWeight,mul_left_comm (Real.exp _ ^ 2) c] using ha.const_mul c

private theorem w_add {o : V} {R τ : ℝ} {a b : Scalar} (ha : integrableWeight o R τ a)
    (hb : integrableWeight o R τ b) :
    weighted o R τ (fun x => a x+b x) = weighted o R τ a+weighted o R τ b := by
  simpa only [weighted,mul_add] using integral_add ha hb

private theorem w_scale (o : V) (R τ c : ℝ) (a : Scalar) :
    weighted o R τ (fun x => c*a x) = c*weighted o R τ a := by
  simp only [weighted,mul_left_comm (Real.exp _ ^ 2) c,integral_const_mul]

private theorem wi_sum {ι : Type*} [Fintype ι] {o : V} {R τ : ℝ} {f : ι → Scalar}
    (h : ∀ i,integrableWeight o R τ (f i)) : integrableWeight o R τ (fun x => ∑ i, f i x) := by
  simpa only [integrableWeight,mul_sum] using integrable_finset_sum Finset.univ (fun i _ => h i)

private theorem weighted_forcing {o : V} {R τ H : ℝ} {f s e : Scalar}
    (nn : ∀ x,0≤f x) (hs : integrableWeight o R τ s) (he : integrableWeight o R τ e)
    (bound : ∀ x,f x≤H*s x+e x) : weighted o R τ f≤H*weighted o R τ s+weighted o R τ e := by
  have large := wi_add (wi_scale (c:=H) hs) he
  have mono : weighted o R τ f≤weighted o R τ (fun x => H*s x+e x) :=
    integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (nn x)) large
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (bound x) (sq_nonneg _))
  rwa [w_add (wi_scale hs) he,w_scale] at mono

/-- Common scalar bounds for the components of a compact coupled test. -/
structure Bounds (o : V) (R τ k : ℝ) (Z : Field) (f : Fin 3 → Scalar) (v : Option (Fin 3) → Scalar) : Prop where
  laplace : ∀ i j, τ*(stage τ j)^2*layerEnergy o R τ j (f i) ≤
      (32*5600^2)*(∫ x, (Real.exp (τ*interfacePhase o R x)*tokamakLaplacian (f i) x)^2)
  transport : ∀ i, (τ*k)^2*(∫ x, (Real.exp (τ*interfacePhase o R x)*v i x)^2) ≤
      ∫ x, (Real.exp (τ*interfacePhase o R x)*act Z (v i) x)^2

def lower (f : Fin 3 → Scalar) (v : Option (Fin 3) → Scalar) (x : V) :=
  layers f 0 x+layers f 1 x+squares v x
def upper (f : Fin 3 → Scalar) (v : Option (Fin 3) → Scalar) (x : V) :=
  layers f 0 x+layers f 1 x+layers f 2 x+squares v x

/-- Integrated local Carleman bound for three elliptic components and the
four transport components. Only pointwise differential inequalities enter.
The constant A is chosen before the parameter τ or the compact tests. -/
theorem coupled_energy {o : V} {R τ k H A : ℝ} {Z : Field} {f : Fin 3 → Scalar} {v : Option (Fin 3) → Scalar}
    {e : Scalar} (rp : 0<R) (kp : 0<k) (hp : 1≤H) (ap : 1≤A)
    (scaleE : 3*(32*5600^2)*H≤A) (scaleT : H≤k^2*A) (large : 16*A^2≤τ)
    (sf : ∀ i,ContDiff ℝ ∞ (f i)) (cf : ∀ i,HasCompactSupport (f i)) (af : ∀ i,tsupport (f i)⊆annulus o R)
    (sv : ∀ i,ContDiff ℝ ∞ (v i)) (cv : ∀ i,HasCompactSupport (v i)) (av : ∀ i,tsupport (v i)⊆annulus o R)
    (cz : ∀ i,∀ x∈tsupport (v i), ContinuousAt Z x)
    (ee : integrableWeight o R τ e) (en : ∀ x,0≤e x)
    (est : Bounds o R τ k Z f v)
    (lap : ∀ x,squares (fun i => tokamakLaplacian (f i)) x≤H*lower f v x+e x)
    (tr : ∀ x,squares (fun i => act Z (v i)) x≤H*upper f v x+e x) :
    let w := weighted o R τ
    τ^3*w (layers f 0)+τ*w (layers f 1)+τ⁻¹*w (layers f 2)+4*A*w (squares v) ≤ 4*A*w e := by
  intro w
  let C : ℝ := 32*5600^2
  have ip (i j) : integrableWeight o R τ (coordinateSquare j (f i)) := smooth_weighted_integrable rp (cf i) (af i)
    (fun x _ => (coord_cont (sf i) j).continuousAt) (fun _ hx => coord_zero (not_mem_tsupport_iff_eventuallyEq.mp hx) j)
  have il (j) : integrableWeight o R τ (layers f j) := wi_sum (fun i => ip i j)
  have iv (i) : integrableWeight o R τ (fun x => (v i x)^2) := smooth_weighted_integrable rp (cv i) (av i)
    (fun x _ => ((sv i).continuous.continuousAt).pow 2) (fun x hx => by simp [(not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds])
  have it := wi_sum iv
  have id (i) : integrableWeight o R τ (fun x => (tokamakLaplacian (f i) x)^2) := by
    have test : TokamakPuncturedTest o R (f i) := ⟨sf i,cf i,fun x hx =>
      ⟨(by linarith [(af i hx).1] : 0<cartLength (x-o)),(af i hx).2⟩⟩
    exact smooth_weighted_integrable rp (cf i) (af i)
      (fun x _ => (punctured_test_laplacian test).1.continuous.continuousAt.pow 2)
      (fun x hx => by simp [lap_zero (not_mem_tsupport_iff_eventuallyEq.mp hx)])
  have iz (i) : integrableWeight o R τ (fun x => (act Z (v i) x)^2) := by
    apply smooth_weighted_integrable rp (cv i) (av i)
    · intro x hx
      exact (isBoundedBilinearMap_apply.continuous.continuousAt.comp (((sv i).fderiv_right (m:=∞) (by simp)).continuous.continuousAt.prodMk (cz i x hx))).pow 2
    · intro x hx
      simp [act,(not_mem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜:=ℝ)]
  have lp (j) : 0≤w (layers f j) := integral_nonneg fun x => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun i _ => coordinate_pos (sf i) j x)
  have tp : 0≤w (squares v) := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have ep : 0≤w e := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (en x)
  have dp := weighted_forcing (fun x => sum_nonneg fun _ _ => sq_nonneg _) (wi_add (wi_add (il 0) (il 1)) it) ee lap
  have zp := weighted_forcing (fun x => sum_nonneg fun _ _ => sq_nonneg _) (wi_add (wi_add (wi_add (il 0) (il 1)) (il 2)) it) ee tr
  simp only [w_add (wi_add (il 0) (il 1)) it,w_add (il 0) (il 1)] at dp
  simp only [w_add (wi_add (wi_add (il 0) (il 1)) (il 2)) it,w_add (wi_add (il 0) (il 1)) (il 2),w_add (il 0) (il 1)] at zp
  let D := w (squares (fun i => tokamakLaplacian (f i)))
  let T := w (squares (fun i => act Z (v i)))
  have elliptic (j : Fin 3) : τ*(stage τ j)^2*w (layers f j) ≤ C*D := by
    change τ*(stage τ j)^2 * weighted o R τ (fun x => ∑ i, coordinateSquare j (f i) x) ≤ C * weighted o R τ (fun x => ∑ i,(tokamakLaplacian (f i) x)^2)
    rw [weighted_family (fun i => ip i j), weighted_family id, mul_sum,mul_sum]
    apply sum_le_sum; intro i _
    simpa only [C,weighted,mul_pow] using est.laplace i j
  have transport : (τ*k)^2*w (squares v) ≤ T := by
    change (τ*k)^2*weighted o R τ (fun x => ∑ i,(v i x)^2) ≤ weighted o R τ (fun x => ∑ i,(act Z (v i) x)^2)
    rw [weighted_family iv,weighted_family iz,mul_sum]
    apply sum_le_sum; intro i _
    simpa only [weighted,mul_pow] using est.transport i
  have τone : 1≤τ := by nlinarith only [large,ap,sq_nonneg (A-1)]
  let E := τ^3*w (layers f 0)+τ*w (layers f 1)+τ⁻¹*w (layers f 2)
  have s := scales τone (lp 0) (lp 1) (lp 2)
  have e0 := elliptic 0
  have e1 := elliptic 1
  have e2 := elliptic 2
  change τ*τ^2*_≤_ at e0
  change τ*(1:ℝ)^2*_≤_ at e1
  change τ*(τ⁻¹)^2*_≤_ at e2
  have inv : τ*(τ⁻¹)^2=τ⁻¹ := by field_simp; ring
  rw [inv] at e2
  rw [show τ*τ^2=τ^3 by ring] at e0
  rw [one_pow,mul_one] at e1
  have esum : E ≤ 3*C*D := (add_le_add (add_le_add e0 e1) e2).trans_eq (by ring)
  change D ≤ H*(w (layers f 0)+w (layers f 1)+w (squares v))+w e at dp
  change T ≤ H*(w (layers f 0)+w (layers f 1)+w (layers f 2)+w (squares v))+w e at zp
  have ef := mul_le_mul_of_nonneg_right hp ep
  have cpos : 0≤3*C := by norm_num [C]
  have p0 := lp 0
  have p1 := lp 1
  have p2 := lp 2
  have tpos : 0<τ := zero_lt_one.trans_le τone
  have ell : E≤A*((w (layers f 0)+w (layers f 1))+w (squares v)+w e) := calc
    _ ≤ 3*C*D := esum
    _ ≤ 3*C*(H*((w (layers f 0)+w (layers f 1))+w (squares v)+w e)) :=
      mul_le_mul_of_nonneg_left (by linarith only [dp,ef]) cpos
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right scaleE (by positivity)
  let rest := w (layers f 0)+w (layers f 1)+w (layers f 2)+w (squares v)+w e
  have restNN : 0≤rest := by dsimp only [rest]; positivity
  have trans : τ^2*w (squares v) ≤ A*rest := (mul_le_mul_left (sq_pos_of_pos kp)).mp <| calc
    _ = (τ*k)^2*w (squares v) := by ring
    _ ≤ T := transport
    _ ≤ H*rest := by dsimp only [rest]; linarith only [zp,ef]
    _ ≤ k^2*(A*rest) := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right scaleT restNN
  have epos : 0≤E := by dsimp only [E]; positivity
  exact absorb_system ap large (add_nonneg (lp 0) (lp 1)) epos tp ep s.1 s.2 ell trans

#print axioms absorb_system
#print axioms coupled_energy
end QSR.TokamakInterfaceWeight
