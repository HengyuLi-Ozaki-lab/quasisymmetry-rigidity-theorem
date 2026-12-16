import QSR.Release2.a3_product.shared_estimate

/-! Compose the true three-layer Laplacian inequality with a two-layer estimate for L.
The latter remains an explicit premise, required only for the input Δf. -/
noncomputable section
namespace QSR.ProductPhase
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth MeasureTheory Set Filter
open scoped Topology
open private mixed_eq from QSR.Release2.front_coupling.phase_hessian

theorem derivative_support (i : Fin 3) (f : Smooth) : tsupport (D i f).value⊆tsupport f.value := by
  change closure (Function.support (fun x => fderiv ℝ f.value x (basisVec i)))⊆_
  apply (closure_mono (t:=Function.support (fderiv ℝ f.value)) _).trans (tsupport_fderiv_subset (𝕜:=ℝ) (f:=f.value))
  intro x hx h
  exact hx (by change fderiv ℝ f.value x (basisVec i)=0; rw [h]; rfl)

private theorem D_total (i : Fin 3) (f : Fin 3→Smooth) : D i (total f)=total (fun j => D i (f j)) := by
  apply Smooth.mk.injEq .. |>.mpr
  funext x
  change D i (total f) x=total (fun j => D i (f j)) x
  simp only [total,D_add,add_val]

theorem lap_derivative (i : Fin 3) (f : Smooth) : lap (D i f)=D i (lap f) := by
  simp only [lap,D_total]
  congr 1
  funext j
  rw [mixed_eq j i f,mixed_eq i j (D j f)]

private theorem weighted_total (τ : ℝ) (φ : Smooth) (a : Fin 3→Smooth) (ha : ∀ i,CS (a i)) :
    weighted τ φ (total a)=∑ i,weighted τ φ (a i) := by
  let W := square (expScale τ φ)
  have e : W*total a=total (fun i => W*a i) := by
    apply Smooth.mk.injEq .. |>.mpr
    funext x
    change (W*total a) x=total (fun i => W*a i) x
    simp only [total_val,mul_val,Finset.mul_sum]
  change FrontCarleman.integral (W*total a)=_
  exact (congrArg FrontCarleman.integral e).trans (int_total (fun i => CS_mul_left (ha i)))

def thirdSq (f : Smooth) := total (fun i => hessSq (D i f))
def fourthOrderEnergy (τ : ℝ) (φ f : Smooth) :=
  τ^6*weighted τ φ (square f)+τ^4*weighted τ φ (gradSq f)+
    τ^2*weighted τ φ (hessSq f)+weighted τ φ (thirdSq f)

theorem third_tensor (f : Smooth) (x : V) :
    thirdSq f x=∑ i,∑ j,∑ k,(D j (D k (D i f)) x)^2 := by
  simp only [thirdSq,hessSq,total_val,square,mul_val,pow_two]

private theorem grad_test_sum (f : Smooth) : total (fun i => gradSq (D i f))=hessSq f := by
  apply Smooth.mk.injEq .. |>.mpr
  funext x
  change total (fun i => gradSq (D i f)) x=hessSq f x
  simp only [gradSq,gradProd,hessSq,total_val,square,mul_val]
  rw [Finset.sum_comm]

/-- The second estimate is applied only at Δf. The first uses f and its three
real Cartesian first derivatives, with the identical weight and support region. -/
theorem compose_at_test (φ f : Smooth) (O : Set V) (L : Smooth→Smooth) {τ C K : ℝ}
    (tp : 0<τ) (cp : 0≤C) (fc : CS f) (supp : tsupport f.value⊆O)
    (first : ∀ z : Smooth,CS z → tsupport z.value⊆O →
      τ^3*weighted τ φ (square z)+τ*weighted τ φ (gradSq z)+τ⁻¹*weighted τ φ (hessSq z)≤
        C*weighted τ φ (square (lap z)))
    (second : τ^3*weighted τ φ (square (lap f))+τ*weighted τ φ (gradSq (lap f))≤
      K*weighted τ φ (square (L (lap f)))) :
    fourthOrderEnergy τ φ f≤(C*K)*weighted τ φ (square (L (lap f))) := by
  have base := mul_le_mul_of_nonneg_left (first f fc supp) (pow_nonneg tp.le 3)
  have ge : 0≤weighted τ φ (gradSq f) := integral_nonneg fun x => mul_nonneg (mul_self_nonneg _)
    (by simp only [gradSq,gradProd,total_val,mul_val];exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  have he : 0≤weighted τ φ (hessSq f) := integral_nonneg fun x => mul_nonneg (mul_self_nonneg _)
    (by simp only [hessSq,total_val,square,mul_val];exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)))
  have derivatives := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 3) _ =>
    first (D i f) (CS_D fc i) ((derivative_support i f).trans supp))
  have lc : CS (lap f) := CS_total (fun i => CS_D (CS_D fc i) i)
  have grads (z : Smooth) (cz : CS z) :
      ∑ i,weighted τ φ (square (D i z))=weighted τ φ (gradSq z) :=
    (weighted_total τ φ _ (fun i => CS_mul_right (b:=D i z) (CS_D cz i))).symm
  have hess : ∑ i,weighted τ φ (gradSq (D i f))=weighted τ φ (hessSq f) := by
    rw [←weighted_total τ φ _ (fun i => grad_cs (CS_D fc i)),grad_test_sum]
  have thirds : ∑ i,weighted τ φ (hessSq (D i f))=weighted τ φ (thirdSq f) :=
    (weighted_total τ φ _ (fun i => hessian_cs (CS_D fc i))).symm
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,lap_derivative,grads f fc,grads (lap f) lc,hess,thirds] at derivatives
  have grad := mul_le_mul_of_nonneg_left derivatives tp.le
  have cs := mul_le_mul_of_nonneg_left second cp
  have ti : τ*τ⁻¹=1 := mul_inv_cancel₀ tp.ne'
  have t3 : τ^3*τ⁻¹=τ^2 := by calc
    _ = τ^2*(τ*τ⁻¹) := by ring
    _ = _ := by rw [ti,mul_one]
  dsimp only [fourthOrderEnergy]
  simp only [mul_add,←mul_assoc,ti,t3,one_mul] at base grad
  nlinarith only [base,grad,cs,mul_nonneg (pow_nonneg tp.le 4) ge,mul_nonneg (sq_nonneg τ) he]

/-- The variable second-order factor in non-divergence form. -/
def hessianOperator (A : Coefficients) (z : Smooth) : Smooth :=
  total fun i => total fun j => A i j * D i (D j z)

abbrev ThirdCoefficients := Fin 3 → Fin 3 → Fin 3 → Smooth
def thirdTerm (a : ThirdCoefficients) (f : Smooth) : Smooth :=
  total fun i => total fun j => total fun k => a i j k * D j (D k (D i f))
def rowSq (a : ThirdCoefficients) (x : V) := ∑ i,∑ j,∑ k,(a i j k x)^2

theorem third_cauchy (a : ThirdCoefficients) (f : Smooth) (x : V) :
    (thirdTerm a f x)^2 ≤ rowSq a x * thirdSq f x := by
  let u := fun z : Fin 3 × Fin 3 × Fin 3 => a z.1 z.2.1 z.2.2 x
  let v := fun z : Fin 3 × Fin 3 × Fin 3 => D z.2.1 (D z.2.2 (D z.1 f)) x
  simpa only [u,v,Fintype.sum_prod_type,thirdTerm,total_val,mul_val,rowSq,third_tensor] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private theorem third_nonneg (f : Smooth) (x : V) : 0≤thirdSq f x := by
  rw [third_tensor]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem weighted_nonneg {τ : ℝ} {φ z : Smooth} (h : ∀ x,0≤z x) :
    0≤weighted τ φ z := integral_nonneg fun x => mul_nonneg (mul_self_nonneg _) (h x)

private theorem third_controlled (τ : ℝ) (φ f : Smooth) :
    weighted τ φ (thirdSq f)≤fourthOrderEnergy τ φ f := by
  have f0 := weighted_nonneg (τ:=τ) (φ:=φ) (z:=square f) (fun _ => mul_self_nonneg _)
  have f1 := weighted_nonneg (τ:=τ) (φ:=φ) (z:=gradSq f) (fun x => by
    simp only [gradSq,gradProd,total_val,mul_val];exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have f2 := weighted_nonneg (τ:=τ) (φ:=φ) (z:=hessSq f) (fun x => by
    simp only [hessSq,total_val,square,mul_val];exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  dsimp only [fourthOrderEnergy]
  linarith only [mul_nonneg (show 0≤τ^6 by positivity) f0,mul_nonneg (show 0≤τ^4 by positivity) f1,
    mul_nonneg (sq_nonneg τ) f2]

/-- The coefficient bound is local to the closed support. The full tensor row
is measured in squared Frobenius norm, with no factor lost in dimension. -/
theorem absorb_third (τ : ℝ) (φ f G : Smooth) (a : ThirdCoefficients) {J k : ℝ}
    (fc : CS f) (gc : CS G) (jn : 0≤J) (kn : 0≤k)
    (row : ∀ x∈tsupport f.value,rowSq a x≤k)
    (small : 2*J*k<1)
    (est : fourthOrderEnergy τ φ f≤J*weighted τ φ (square G)) :
    fourthOrderEnergy τ φ f≤(2*J/(1-2*J*k))*weighted τ φ (square (G+thirdTerm a f)) := by
  let R := thirdTerm a f
  let W := square (expScale τ φ)
  have rc : CS R := CS_total fun i => CS_total fun j => CS_total fun k =>
    CS_mul_left (CS_D (CS_D (CS_D fc i) k) j)
  have tc : CS (thirdSq f) := CS_total fun i => hessian_cs (CS_D fc i)
  have point (x : V) : (R x)^2≤k*thirdSq f x := by
    by_cases h : x∈tsupport f.value
    · exact (third_cauchy a f x).trans (mul_le_mul_of_nonneg_right (row x h) (third_nonneg f x))
    · have van (i j l : Fin 3) : D j (D l (D i f)) x=0 :=
        (not_mem_tsupport_iff_eventuallyEq.mp (fun hx => h
          (derivative_support i f (derivative_support l (D i f) (derivative_support j (D l (D i f)) hx))))).self_of_nhds
      have zero : R x=0 := by simp only [R,thirdTerm,total_val,mul_val,van,mul_zero,Finset.sum_const_zero]
      simpa only [zero,zero_pow (by decide : 2≠0)] using mul_nonneg kn (third_nonneg f x)
  have weightedBound := int_mono (a:=W*square G) (b:=cn 2*(W*square (G+R))+cn (2*k)*(W*thirdSq f))
    (CS_mul_left (CS_mul_right gc))
    (CS_add (CS_mul_left (CS_mul_left (CS_mul_right (CS_add gc rc)))) (CS_mul_left (CS_mul_left tc))) (fun x => by
      simp only [add_val,mul_val,cn_val,square]
      have le : (G x)^2≤2*((G x)+(R x))^2+2*k*thirdSq f x := by
        nlinarith only [point x,sq_nonneg (G x+2*R x)]
      have ww : 0≤W x := mul_self_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left le ww])
  rw [int_add (a:=cn 2*(W*square (G+R))) (b:=cn (2*k)*(W*thirdSq f))
    (CS_mul_left (CS_mul_left (CS_mul_right (CS_add gc rc)))) (CS_mul_left (CS_mul_left tc)),
    int_scale,int_scale] at weightedBound
  change weighted τ φ (square G)≤2*weighted τ φ (square (G+R))+(2*k)*weighted τ φ (thirdSq f) at weightedBound
  have mid := est.trans (mul_le_mul_of_nonneg_left weightedBound jn)
  have ene := mul_le_mul_of_nonneg_left (third_controlled τ φ f) (show 0≤J*(2*k) by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0<1-2*J*k)]
  nlinarith only [mid,ene]

/-- The common physical phase supplies the first factor and the real bracket
certificate. Only the integral two-layer estimate for the other factor is an
extra premise, explicitly displayed even on a single test. -/
theorem shared_composition (d : Smooth) (e g : Components) (S : Smooth) {y : V}
    (small : rankSize d e g y<1) (reg : 0<normSq (normal S y)) (level : S y=0) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      let φ := expScale (-lam) S
      let A := rankMatrix d e g
      (∀ x∈O,∀ τ>0,∀ ξ : V, realPart A φ τ ξ x=0 → 4*τ^3*(lam*φ x)^3≤poisson A φ τ x ξ) ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,∀ K : ℝ,
        τ^3*weighted τ φ (square (lap f))+τ*weighted τ φ (gradSq (lap f))≤
          K*weighted τ φ (square (hessianOperator A (lap f))) →
        fourthOrderEnergy τ φ f≤(C*K)*weighted τ φ (square (hessianOperator A (lap f))) := by
  obtain ⟨lam,O,C,T,lp,op,yp,cp,tp,first,bracket⟩ := shared_estimate_and_poisson d e g S small reg level
  refine ⟨lam,O,C,T,lp,op,yp,cp,tp,fun x hx => bracket x hx d (Or.inr rfl),?_⟩
  intro f fc supp τ ht K second
  exact compose_at_test _ f O _ (zero_lt_one.trans_le (tp.trans ht)) cp.le fc supp
    (fun z zc zs => first z zc zs τ ht) second

/-- Squared third-order row norm after a scalar rescaling of its coefficients. -/
theorem row_rescale (ρ : ℝ) (a : ThirdCoefficients) (x : V) :
    rowSq (fun i j k => cn ρ * a i j k) x=ρ^2*rowSq a x := by
  simp only [rowSq,mul_val,cn_val,mul_pow,Finset.mul_sum]

/-- Ready-to-use composition with a scaled actual differential perturbation.
The constants are those of the two actual factor estimates at this scale. -/
theorem shared_scaled_composition (d : Smooth) (e g : Components) (S : Smooth) {y : V}
    (small : rankSize d e g y<1) (reg : 0<normSq (normal S y)) (level : S y=0) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      let φ := expScale (-lam) S
      let A := rankMatrix d e g
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,∀ K≥0,
        τ^3*weighted τ φ (square (lap f))+τ*weighted τ φ (gradSq (lap f))≤
          K*weighted τ φ (square (hessianOperator A (lap f))) →
        ∀ (a : ThirdCoefficients) (ρ m : ℝ), 0≤m → (∀ x∈tsupport f.value,rowSq a x≤m) →
        2*(C*K)*(ρ^2*m)<1 →
        fourthOrderEnergy τ φ f ≤ 2*(C*K)/(1-2*(C*K)*(ρ^2*m))*
          weighted τ φ (square (hessianOperator A (lap f)+thirdTerm (fun i j k => cn ρ*a i j k) f)) := by
  obtain ⟨lam,O,C,T,lp,op,inside,cp,tp,_,est⟩ := shared_composition d e g S small reg level
  refine ⟨lam,O,C,T,lp,op,inside,cp,tp,?_⟩
  dsimp only
  intro f fc supp τ ht K kn second a ρ m mn row absorb
  have lc : CS (lap f) := CS_total fun i => CS_D (CS_D fc i) i
  exact absorb_third τ _ f _ _ fc
    (CS_total fun i => CS_total fun j => CS_mul_left (CS_D (CS_D lc j) i))
    (mul_nonneg cp.le kn) (mul_nonneg (sq_nonneg ρ) mn)
    (fun x hx => by rw [row_rescale]; exact mul_le_mul_of_nonneg_left (row x hx) (sq_nonneg ρ))
    absorb (est f fc supp τ ht K second)

#print axioms derivative_support
#print axioms lap_derivative
#print axioms third_tensor
#print axioms compose_at_test
#print axioms third_cauchy
#print axioms absorb_third
#print axioms shared_composition
#print axioms row_rescale
#print axioms shared_scaled_composition
end QSR.ProductPhase
