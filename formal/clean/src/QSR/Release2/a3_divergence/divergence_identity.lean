import QSR.Release2.a3_divergence.divergence_ops
import Mathlib.Tactic

noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth Set

def vectorTimes (v : VectorField) (f : Smooth) : VectorField := fun i => v i*f

theorem div_product (v : VectorField) (f : Smooth) (x : V) :
    divergence (vectorTimes v f) x=divergence v x*f x+along v f x := by
  simp only [vectorTimes,divergence,along,total_val,D_mul,mul_val,Finset.sum_add_distrib,Finset.sum_mul]

private theorem along_mul (v : VectorField) (f g : Smooth) (x : V) :
    along v (f*g) x=along v f x*g x+f x*along v g x := by
  simp only [along,total_val,D_mul,mul_val,Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem self_adjoint (A : MatrixField) (hA : Symmetric A) (w z : Smooth) (x : V) :
    along (aGrad A w) z x=along (aGrad A z) w x := by
  simp only [along,aGrad,total,add_val,mul_val,hA (1:Fin 3) 0,hA (2:Fin 3) 0,hA (2:Fin 3) 1]
  ring

private theorem differentiate_energy (A : MatrixField) (hA : Symmetric A) (v : VectorField)
    (w : Smooth) (x : V) :
    4*along (aGrad A w) (along v w) x - 2*along v (energy A w) x =
      4*(total (fun i => total (fun j => aGrad A w i * D i (v j) * D j w)) x)
      -2*(total (fun i => total (fun j => along v (A i j) * D i w * D j w)) x) := by
  simp only [energy,along,aGrad,total,D_add,D_mul,add_val,mul_val,hA (1:Fin 3) 0,
    hA (2:Fin 3) 0,hA (2:Fin 3) 1,D_comm (1:Fin 3) 0 w x,
    D_comm (2:Fin 3) 0 w x,D_comm (2:Fin 3) 1 w x]
  ring

private theorem grad_reduction (A : MatrixField) (hA : Symmetric A) (φ w : Smooth) (x : V) :
    4*along (aGrad A w) (along (aGrad A φ) w) x
    -2*along (aGrad A φ) (energy A w) x=gradBulk A φ w x := by
  simpa only [gradBulk,twist,driftA,sub_val,mul_val,cn_val] using
    differentiate_energy A hA (aGrad A φ) w x

private theorem cs_aGrad (A : MatrixField) {w : Smooth} (hw : CS w) (i : Fin 3) :
    CS (aGrad A w i) := CS_total fun j => CS_mul_left (CS_D hw j)
theorem cs_DA (A : MatrixField) {w : Smooth} (hw : CS w) : CS (DA A w) :=
  CS_total fun i => CS_D (cs_aGrad A hw i) i
theorem cs_along (v : VectorField) {w : Smooth} (hw : CS w) : CS (along v w) :=
  CS_total fun i => CS_mul_left (CS_D hw i)
theorem cs_even (A : MatrixField) (τ : ℝ) (φ w : Smooth) (hw : CS w) : CS (evenPart A τ φ w) :=
  CS_add (cs_DA A hw) (CS_mul_left hw)
theorem cs_odd (A : MatrixField) (τ : ℝ) (φ w : Smooth) (hw : CS w) : CS (oddPart A τ φ w) :=
  CS_mul_left (CS_add (CS_mul_left (cs_along _ hw)) (CS_mul_left hw))

theorem cs_gradBulk (A : MatrixField) (φ w : Smooth) (hw : CS w) : CS (gradBulk A φ w) :=
  CS_sub (CS_mul_left (CS_total fun _ => CS_total fun j => CS_mul_left (CS_D hw j)))
    (CS_mul_left (CS_total fun _ => CS_total fun j => CS_mul_left (CS_D hw j)))

private theorem zero_div (v : VectorField) (h : ∀ i,CS (v i)) : integral (divergence v)=0 := by
  rw [divergence,int_total fun i => CS_D (h i) i]
  exact Finset.sum_eq_zero fun i _ => int_zero_D (h i) i

private theorem smooth_ext {f g : Smooth} (equal : ∀ x : V,f x=g x) : f=g :=
  (Smooth.mk.injEq ..).mpr (funext equal)

theorem test_DA (A : MatrixField) (w : Smooth) (hw : CS w) :
    integral (DA A w*w) = - integral (energy A w) := by
  let flux := vectorTimes (aGrad A w) w
  have eqn : divergence flux=DA A w*w + energy A w :=
    smooth_ext (fun x => div_product (aGrad A w) w x)
  have z := zero_div flux (fun _ => CS_mul_left hw)
  rw [eqn,int_add (a:=DA A w*w) (b:=energy A w) (CS_mul_left hw) (cs_along _ hw)] at z
  linarith

theorem test_even (A : MatrixField) (τ : ℝ) (φ w : Smooth) (hw : CS w) :
    integral (evenPart A τ φ w*w) = -integral (energy A w)+τ^2*integral (phaseB A φ*square w) := by
  have eqn : evenPart A τ φ w*w=DA A w*w+cn (τ^2)*(phaseB A φ*square w) := by
    apply smooth_ext
    intro x
    simp only [evenPart,square,add_val,mul_val,cn_val]
    ring
  rw [eqn,int_add (a:=DA A w*w) (b:=cn (τ^2)*(phaseB A φ*square w)) (CS_mul_left hw)
    (CS_mul_left (CS_mul_left (CS_mul_left hw))),int_scale,test_DA A w hw]

/-- The five Cartesian fluxes whose integrated divergence vanishes. -/
private def crossFlux (A : MatrixField) (τ : ℝ) (φ w : Smooth) (i : Fin 3) : Smooth :=
  let v := aGrad A φ
  let u := aGrad A w
  let c := phaseC A φ
  let b := phaseB A φ
  cn (-4*τ)*vectorTimes u (along v w) i
  +cn (-2*τ)*vectorTimes u (c*w) i
  +cn (2*τ)*vectorTimes v (energy A w) i
  +cn τ*vectorTimes (aGrad A c) (square w) i
  +cn (-2*τ^3)*vectorTimes v (b*square w) i

private theorem crossFlux_cs (A : MatrixField) (τ : ℝ) (φ w : Smooth) (hw : CS w) (i : Fin 3) :
    CS (crossFlux A τ φ w i) :=
  CS_add (CS_add (CS_add (CS_add (CS_mul_left (CS_mul_left (cs_along _ hw)))
      (CS_mul_left (CS_mul_left (CS_mul_left hw))))
    (CS_mul_left (CS_mul_left (cs_along _ hw))))
    (CS_mul_left (CS_mul_left (CS_mul_left hw))))
    (CS_mul_left (CS_mul_left (CS_mul_left (CS_mul_left hw))))

private theorem expand_flux (A : MatrixField) (τ : ℝ) (φ w : Smooth) (x : V) :
  divergence (crossFlux A τ φ w) x =
    (-4*τ)*divergence (vectorTimes (aGrad A w) (along (aGrad A φ) w)) x +
    (-2*τ)*divergence (vectorTimes (aGrad A w) (phaseC A φ*w)) x +
    (2*τ)*divergence (vectorTimes (aGrad A φ) (energy A w)) x +
    τ*divergence (vectorTimes (aGrad A (phaseC A φ)) (square w)) x +
    (-2*τ^3)*divergence (vectorTimes (aGrad A φ) (phaseB A φ*square w)) x := by
  simp only [divergence,total,add_val,crossFlux,D_add,D_mul,D_cn,cn_val,mul_val]
  ring

private theorem differential_cross (A : MatrixField) (hA : Symmetric A) (τ : ℝ) (φ w : Smooth) (x : V) :
    2*evenPart A τ φ w x*oddPart A τ φ w x=divergence (crossFlux A τ φ w) x+
      τ*gradBulk A φ w x+2*τ^3*rateB A φ x*(w x)^2-τ*DA A (phaseC A φ) x*(w x)^2 := by
  have g := grad_reduction A hA φ w x
  have z := self_adjoint A hA w (phaseC A φ) x
  rw [expand_flux]
  simp only [div_product,square,along_mul,evenPart,oddPart,add_val,mul_val,cn_val]
  dsimp only [phaseC,DA,energy,rateB] at *
  linear_combination τ * g + 2*τ*w x*z

/-- The exact integrated cross term. Derivatives of every variable matrix
coefficient are retained. No ellipticity or sign condition is required. -/
theorem cross_identity (A : MatrixField) (hA : Symmetric A) (τ : ℝ) (φ w : Smooth) (hw : CS w) :
    2*integral (evenPart A τ φ w * oddPart A τ φ w) =
      τ*integral (gradBulk A φ w)+2*τ^3*integral (rateB A φ*square w)
       -τ*integral (DA A (phaseC A φ)*square w) := by
  let z := divergence (crossFlux A τ φ w)
  let t := cn τ*gradBulk A φ w
  let b := cn (2*τ^3)*(rateB A φ*square w)
  let c := cn τ*(DA A (phaseC A φ)*square w)
  have cz : CS z := CS_total fun i => CS_D (crossFlux_cs A τ φ w hw i) i
  have ct : CS t := CS_mul_left (cs_gradBulk A φ w hw)
  have cb : CS b := CS_mul_left (CS_mul_left (CS_mul_left hw))
  have cc : CS c := CS_mul_left (CS_mul_left (CS_mul_left hw))
  have eqn : cn 2*(evenPart A τ φ w * oddPart A τ φ w)=z+t+b-c := by
    apply smooth_ext
    intro x
    simp only [z,t,b,c,add_val,sub_val,mul_val,square,cn_val]
    linear_combination differential_cross A hA τ φ w x
  have integrals := congrArg integral eqn
  rw [int_scale,int_sub (a:=z+t+b) (b:=c) (CS_add (CS_add cz ct) cb) cc,
    int_add (a:=z+t) (b:=b) (CS_add cz ct) cb,int_add (a:=z) (b:=t) cz ct,
    show integral z=0 from zero_div _ (crossFlux_cs A τ φ w hw),zero_add] at integrals
  simpa only [t,b,c,int_scale] using integrals

#print axioms test_DA
#print axioms test_even
#print axioms cross_identity
end QSR.Divergence
