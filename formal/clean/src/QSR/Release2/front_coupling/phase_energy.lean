import QSR.Release2.front_coupling.cartesian_phase

/-! Coercivity and the Cartesian Hessian norm for a compactly supported conjugated test. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target Smooth MeasureTheory Set Filter
open scoped ContDiff Topology
open private firstFlux_cs secondFlux_cs symPart_cs from QSR.Release2.front_coupling.cartesian_phase
set_option maxHeartbeats 1600000

def square (a : Smooth) : Smooth := a*a
def both (t : ℝ) (p w : Smooth) : Smooth := sym t p w+skew t p w
def gradSq (w : Smooth) : Smooth := gradProd w w
def hessSq (w : Smooth) : Smooth := total fun i => total fun j => square (D i (D j w))
def fluxSum (t : ℝ) (p w : Smooth) : Smooth :=
  total fun i => total fun j => D i (firstFlux t p w i j)+D j (secondFlux t p w i j)
def boundaryGrad (w : Smooth) : Smooth := total fun i => D i (w*D i w)
def correctedFlux (t M : ℝ) (p w : Smooth) : Smooth :=
  fluxSum t p w - cn (4*(M+1)*t)*boundaryGrad w

private theorem D_add_eq (i : Fin 3) (a b : Smooth) : D i (a+b)=D i a+D i b := by
  apply Smooth.mk.injEq .. |>.mpr
  exact funext (D_add i a b)

private theorem dot_sum (a b : Fin 3→ℝ) : (∑ i,a i)*(∑ j,b j)=∑ i,∑ j,a i*b j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
private theorem point_fields (t : ℝ) (p w : Smooth) (x : V) :
    2*sym t p w x*skew t p w x = fluxSum t p w x+
      4*t*hess p w w x +4*t^3*hess p p p x*(w x)^2-t*lap (lap p) x*(w x)^2 := by
  have h : 2*sym t p w x*skew t p w x =
      ∑ i : Fin 3,∑ j : Fin 3,(D i (firstFlux t p w i j) x+D j (secondFlux t p w i j) x+bulk t p w i j x) := by
    simp_rw [← pointwise_commutator]
    simp only [sym,skew,total_val,Fin.sum_univ_three]
    ring
  rw [h]
  simp only [fluxSum,hess,lap,total,bulk,add_val,sub_val,mul_val,cn_val,D_add_eq,add_val,Fin.sum_univ_three]
  ring

private theorem grad_identity (t : ℝ) (p w : Smooth) (x : V) :
    boundaryGrad w x=gradSq w x+sym t p w x*w x-t^2*gradSq p x*(w x)^2 := by
  simp only [boundaryGrad,gradSq,gradProd,sym,symPart,total,add_val,mul_val,cn_val,D_mul]
  ring

private theorem cs_fluxSum (t : ℝ) (p w : Smooth) (hw : CS w) :
    CS (fluxSum t p w) := CS_total (fun i => CS_total (fun j => CS_add
      (CS_D (firstFlux_cs t p hw i j) i) (CS_D (secondFlux_cs t p hw i j) j)))
private theorem cs_bd (w : Smooth) (hw : CS w) : CS (boundaryGrad w) :=
  CS_total (fun i => CS_D (CS_mul_right hw) i)

private theorem int_flux (t M : ℝ) (p w : Smooth) (hw : CS w) : integral (correctedFlux t M p w)=0 := by
  have each (i j : Fin 3) : integral (D i (firstFlux t p w i j)+D j (secondFlux t p w i j))=0 := by
    rw [int_add (CS_D (firstFlux_cs t p hw i j) i) (CS_D (secondFlux_cs t p hw i j) j)]
    change (∫ x, D i _ x)+(∫ x, D j _ x)=0
    rw [int_zero_D (firstFlux_cs t p hw i j) i,int_zero_D (secondFlux_cs t p hw i j) j,add_zero]
  have fsum : integral (fluxSum t p w)=0 := by
    rw [fluxSum,int_total (fun i => CS_total (fun j => CS_add (CS_D (firstFlux_cs t p hw i j) i)
      (CS_D (secondFlux_cs t p hw i j) j)))]
    simp_rw [int_total (fun j => CS_add (CS_D (firstFlux_cs t p hw _ j) _) (CS_D (secondFlux_cs t p hw _ j) j)),each]
    simp
  have bd : integral (boundaryGrad w)=0 := by
    rw [boundaryGrad,int_total (fun i => CS_D (CS_mul_right hw) i)]
    simp only [integral,int_zero_D (CS_mul_right hw),Finset.sum_const_zero]
  rw [correctedFlux,int_sub (cs_fluxSum t p w hw) (CS_mul_left (cs_bd w hw)),int_scale,bd,fsum]
  ring

/-- Only the support of the test has to lie in the region with these bounds. -/
structure PhaseBounds (p : Smooth) (S : Set V) (c M K : ℝ) : Prop where
  gradient (x) : x∈S → c≤gradSq p x
  lower (x) : x∈S → ∀ v : V, -M*(∑ i,(v i)^2)≤∑ i,∑ j,D i (D j p) x*v i*v j
  normal (x) : x∈S → (M+2)*gradSq p x≤hess p p p x
  fourth (x) : x∈S → lap (lap p) x≤K

private theorem D_off {w : Smooth} {x : V} (off : x∉tsupport w.value) (i : Fin 3) : D i w x=0 := by
  change fderiv ℝ w.value x _=0
  rw [fderiv_of_not_mem_tsupport ℝ off]; rfl

private theorem point_lower (p w : Smooth) {t c M K : ℝ} (large : 1≤t) (kn : 0≤K)
    (scale : 8*(M+1)^2+K≤c*t) (hp : PhaseBounds p (tsupport w.value) c M K) (x : V) :
    (sym t p w x)^2/2+4*t*gradSq w x+3*c*t^3*(w x)^2 + correctedFlux t M p w x ≤
      (both t p w x)^2 := by
  have tr := point_fields t p w x
  have bd := grad_identity t p w x
  simp only [correctedFlux,sub_val,mul_val,cn_val] at ⊢
  change _≤(sym t p w x+skew t p w x)^2
  have ht : 0≤t := by linarith
  by_cases mem : x∈tsupport w.value
  · have form := hp.lower x mem (fun i => D i w x)
    change -M*(∑ i,(D i w x)^2)≤_ at form
    have low : -M*gradSq w x≤hess p w w x := by
      simpa only [gradSq,gradProd,hess,total_val,mul_val,pow_two] using form
    have nrm := hp.normal x mem
    have grd := hp.gradient x mem
    have qd := hp.fourth x mem
    have hscale : 8*(M+1)^2*t^2+K*t ≤ c*t^3 := by
      have hK := mul_nonneg kn (mul_nonneg ht (sub_nonneg.mpr large))
      nlinarith [mul_le_mul_of_nonneg_right scale (sq_nonneg t)]
    have young := sq_nonneg (sym t p w x + 4*(M+1)*t*w x)
    nlinarith only [tr,bd,young,sq_nonneg (skew t p w x),
      mul_le_mul_of_nonneg_left low (show 0≤4*t by positivity),
      mul_le_mul_of_nonneg_right nrm (show 0≤4*t^3*(w x)^2 by positivity),
      mul_le_mul_of_nonneg_right grd (show 0≤4*t^3*(w x)^2 by positivity),
      mul_le_mul_of_nonneg_right qd (show 0≤t*(w x)^2 by positivity),
      mul_le_mul_of_nonneg_right hscale (sq_nonneg (w x)),
      congrArg (fun q : ℝ => 4*(M+1)*t*q) bd]
  · have zero : w x=0 := (not_mem_tsupport_iff_eventuallyEq.mp mem).self_of_nhds
    have grad0 : gradSq w x=0 := by simp only [gradSq,gradProd,total_val,mul_val,D_off mem,mul_zero,Finset.sum_const_zero]
    have hs0 : hess p w w x=0 := by simp only [hess,total_val,mul_val,D_off mem,mul_zero,Finset.sum_const_zero]
    rw [grad0,zero] at bd ⊢
    rw [hs0,zero] at tr
    simp at bd
    rw [bd]
    nlinarith [sq_nonneg (sym t p w x),sq_nonneg (skew t p w x)]

theorem grad_cs {w : Smooth} (hw : CS w) : CS (gradSq w) :=
  CS_total (fun i => CS_mul_right (CS_D hw i))
theorem both_cs (t : ℝ) (p : Smooth) {w : Smooth} (hw : CS w) : CS (both t p w) :=
  CS_add (CS_total (symPart_cs t p hw))
    (CS_total (fun j => CS_sub (CS_mul_left (CS_D hw j)) (CS_mul_left hw)))
theorem int_mono {a b : Smooth} (ha : CS a) (hb : CS b) (le : ∀ x, a x≤b x) : integral a≤ integral b :=
  integral_mono (a.regular.continuous.integrable_of_hasCompactSupport ha)
    (b.regular.continuous.integrable_of_hasCompactSupport hb) le
theorem integral_square_nonneg (a : Smooth) : 0≤ integral (square a) :=
  integral_nonneg (fun x => mul_self_nonneg (a x))

/-- First-order Carleman inequality with retained symmetric remainder.  All
energies use volume on the physical Euclidean coordinates. -/
theorem carleman_first (p w : Smooth) (hw : CS w) {t c M K : ℝ}
    (large : 1≤t) (kn : 0≤K) (scale : 8*(M+1)^2+K≤c*t)
    (hp : PhaseBounds p (tsupport w.value) c M K) :
    integral (square (sym t p w))/2+4*t*integral (gradSq w)+3*c*t^3*integral (square w)≤
      integral (square (both t p w)) := by
  let A := cn (1/2)*square (sym t p w)
  let G := cn (4*t)*gradSq w
  let W := cn (3*c*t^3)*square w
  have hA : CS A := CS_mul_left (CS_mul_right (CS_total (symPart_cs t p hw)))
  have hG : CS G := CS_mul_left (grad_cs hw)
  have hW : CS W := CS_mul_left (CS_mul_right hw)
  have hf : CS (correctedFlux t M p w) := CS_sub (cs_fluxSum t p w hw) (CS_mul_left (cs_bd w hw))
  have est := int_mono (a:=A+G+W+correctedFlux t M p w) (b:=square (both t p w))
    (CS_add (CS_add (CS_add hA hG) hW) hf) (CS_mul_right (both_cs t p hw)) (fun x => by
      have q := point_lower p w large kn scale hp x
      simpa only [A,G,W,square,add_val,mul_val,cn_val,pow_two,div_eq_mul_inv,one_mul,mul_comm (2:ℝ)⁻¹] using q)
  rw [int_add (CS_add (CS_add hA hG) hW) hf,int_add (CS_add hA hG) hW,int_add hA hG,
    int_flux t M p w hw,add_zero] at est
  dsimp only [A,G,W] at est
  rw [int_scale,int_scale,int_scale] at est
  linarith

#print axioms carleman_first
end QSR.FrontCarleman
