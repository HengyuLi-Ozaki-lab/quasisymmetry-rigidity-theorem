import QSR.TokamakScalarCommutator
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-! Cartesian divergence identity for a general smooth Carleman phase.
Every differential operator below is a Euclidean Fréchet derivative. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target QSR.TokamakScalarCommutator MeasureTheory Set Filter
open scoped ContDiff Topology

structure Smooth where
  value : Scalar
  regular : ContDiff ℝ ∞ value

namespace Smooth
instance : CoeFun Smooth (fun _ => V → ℝ) := ⟨Smooth.value⟩
def cn (t : ℝ) : Smooth := ⟨fun _ => t,contDiff_const⟩
instance : Add Smooth := ⟨fun a b => ⟨a.value+b.value,a.regular.add b.regular⟩⟩
instance : Sub Smooth := ⟨fun a b => ⟨a.value-b.value,a.regular.sub b.regular⟩⟩
instance : Mul Smooth := ⟨fun a b => ⟨a.value*b.value,a.regular.mul b.regular⟩⟩
instance : Neg Smooth := ⟨fun a => ⟨-a.value,a.regular.neg⟩⟩
def D (i : Fin 3) (f : Smooth) : Smooth :=
  ⟨cartesianPartial i f,contDiff_iff_contDiffAt.mpr fun _ =>
      (f.regular.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const⟩

theorem add_val (a b : Smooth) (x : V) : (a+b) x=a x+b x := rfl
theorem sub_val (a b : Smooth) (x : V) : (a-b) x=a x-b x := rfl
theorem mul_val (a b : Smooth) (x : V) : (a*b) x=a x*b x := rfl
theorem neg_val (a : Smooth) (x : V) : (-a) x= -a x := rfl
theorem cn_val (r : ℝ) (x : V) : cn r x=r := rfl
theorem D_mul (i : Fin 3) (a b : Smooth) (x : V) : D i (a*b) x=D i a x*b x+a x*D i b x := by
  change fderiv ℝ (fun y => a y*b y) x _=_
  rw [fderiv_mul (a.regular.differentiable (by simp) x) (b.regular.differentiable (by simp) x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _ = fderiv ℝ a.value x _ * _ + _ * fderiv ℝ b.value x _
  ring
theorem D_add (i : Fin 3) (a b : Smooth) (x : V) : D i (a+b) x=D i a x+D i b x := by
  change fderiv ℝ (fun y => a y+b y) x _=_
  rw [fderiv_add (a.regular.differentiable (by simp) x) (b.regular.differentiable (by simp) x)]
  rfl
theorem D_sub (i : Fin 3) (a b : Smooth) (x : V) : D i (a-b) x=D i a x-D i b x := by
  change fderiv ℝ (fun y => a y-b y) x _=_
  rw [fderiv_sub (a.regular.differentiable (by simp) x) (b.regular.differentiable (by simp) x)]
  rfl
theorem D_cn (i : Fin 3) (r : ℝ) (x : V) : D i (cn r) x=0 := by
  change fderiv ℝ (fun _ : V => r) x _=0
  simp
theorem D_comm (i j : Fin 3) (f : Smooth) (x : V) : D i (D j f) x=D j (D i f) x :=
  cartesian_derivatives_commute isOpen_univ f.regular.contDiffOn (.first i) (.first j) (mem_univ x)

abbrev CS (f : Smooth) := HasCompactSupport f.value
theorem CS_mul_right {a b : Smooth} (h : CS a) : CS (a*b) := h.mul_right
theorem CS_mul_left {a b : Smooth} (h : CS b) : CS (a*b) := h.mul_left
theorem CS_add {a b : Smooth} (ha : CS a) (hb : CS b) : CS (a+b) := ha.add hb
theorem CS_sub {a b : Smooth} (ha : CS a) (hb : CS b) : CS (a-b) := by
  change HasCompactSupport (a.value-b.value)
  have negb : HasCompactSupport (-b.value) := hb.comp_left (g:=fun r : ℝ => -r) neg_zero
  simpa only [sub_eq_add_neg] using ha.add negb
theorem CS_D {f : Smooth} (h : CS f) (i : Fin 3) : CS (D i f) := by
  change HasCompactSupport ((fun A : V →L[ℝ] ℝ => A (basisVec i)) ∘ fderiv ℝ f.value)
  exact h.fderiv (𝕜:=ℝ) |>.comp_left (by simp)

theorem int_zero_D {f : Smooth} (h : CS f) (i : Fin 3) : (∫ x, D i f x)=0 := by
  have iz := (D i f).regular.continuous.integrable_of_hasCompactSupport (CS_D h i) (μ:=volume)
  have base := f.regular.continuous.integrable_of_hasCompactSupport h (μ:=volume)
  have identity := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ : V => (1:ℝ)) (g:=f.value) (v:=basisVec i)
    (by simp)
    (by simpa [D,cartesianPartial] using iz) (by simpa using base)
    (differentiable_const _) (f.regular.differentiable (by simp))
  simpa [D,cartesianPartial] using identity
end Smooth
open Smooth

/-- Coordinate summands of the symmetric and skew parts of the conjugated Laplacian. -/
def symPart (t : ℝ) (p w : Smooth) (i : Fin 3) : Smooth :=
  D i (D i w)+cn (t^2)*D i p*D i p*w
def skewPart (t : ℝ) (p w : Smooth) (j : Fin 3) : Smooth :=
  cn (-2*t)*D j p*D j w-cn t*D j (D j p)*w

/-- The four terms in the two fluxes which disappear after integration by parts. -/
def firstFlux (t : ℝ) (p w : Smooth) (i j : Fin 3) : Smooth :=
  cn (-4*t)*D i w*D j p*D j w-cn (2*t)*D i w*D j (D j p)*w+
    cn t*D i (D j (D j p))*w*w
def secondFlux (t : ℝ) (p w : Smooth) (i j : Fin 3) : Smooth :=
  cn (2*t)*D j p*D i w*D i w-cn (2*t^3)*D i p*D i p*D j p*w*w
def bulk (t : ℝ) (p w : Smooth) (i j : Fin 3) : Smooth :=
  cn (4*t)*D i (D j p)*D i w*D j w +
  cn (4*t^3)*D i (D j p)*D i p*D j p*w*w-cn t*D i (D i (D j (D j p)))*w*w

theorem pointwise_commutator (t : ℝ) (p w : Smooth) (i j : Fin 3) (x : V) :
    2*symPart t p w i x*skewPart t p w j x =
      D i (firstFlux t p w i j) x+D j (secondFlux t p w i j) x+bulk t p w i j x := by
  simp only [symPart,skewPart,firstFlux,secondFlux,bulk,D_mul,D_add,D_sub,D_cn,add_val,sub_val,mul_val,cn_val]
  rw [D_comm j i w x,D_comm j i p x]
  ring

/-- Actual integrals on the physical Cartesian space. -/
def integral (f : Smooth) : ℝ := ∫ x, f x

def total (f : Fin 3 → Smooth) : Smooth := f 0+f 1+f 2
def lap (w : Smooth) : Smooth := total (fun i => D i (D i w))
def gradProd (u v : Smooth) : Smooth := total (fun i => D i u*D i v)
def hess (p a b : Smooth) : Smooth := total (fun i => total (fun j => D i (D j p)*D i a*D j b))
def sym (t : ℝ) (p w : Smooth) : Smooth := total (symPart t p w)
def skew (t : ℝ) (p w : Smooth) : Smooth := total (skewPart t p w)

theorem total_val (a : Fin 3 → Smooth) (x : V) : total a x=∑ i,a i x := by
  simp only [total,add_val,Fin.sum_univ_three]
theorem CS_total {a : Fin 3 → Smooth} (h : ∀ i, CS (a i)) : CS (total a) :=
  CS_add (CS_add (h 0) (h 1)) (h 2)
theorem int_add {a b : Smooth} (ha : CS a) (hb : CS b) : integral (a+b)=integral a+integral b :=
  integral_add (a.regular.continuous.integrable_of_hasCompactSupport ha)
    (b.regular.continuous.integrable_of_hasCompactSupport hb)
theorem int_sub {a b : Smooth} (ha : CS a) (hb : CS b) : integral (a-b)=integral a-integral b :=
  integral_sub (a.regular.continuous.integrable_of_hasCompactSupport ha)
    (b.regular.continuous.integrable_of_hasCompactSupport hb)
theorem int_scale (c : ℝ) (f : Smooth) : integral (cn c*f)=c*integral f :=
  integral_const_mul _ _
theorem int_total {a : Fin 3 → Smooth} (h : ∀ i, CS (a i)) : integral (total a)=∑ i,integral (a i) := by
  simp only [total,Fin.sum_univ_three,int_add (CS_add (h 0) (h 1)) (h 2),int_add (h 0) (h 1)]

private theorem symPart_cs (t : ℝ) (p : Smooth) {w : Smooth} (hw : CS w) (i : Fin 3) : CS (symPart t p w i) :=
  CS_add (CS_D (CS_D hw i) i) (CS_mul_left hw)
private theorem firstFlux_cs (t : ℝ) (p : Smooth) {w : Smooth} (hw : CS w) (i j : Fin 3) : CS (firstFlux t p w i j) :=
  CS_add (CS_sub (CS_mul_left (CS_D hw j)) (CS_mul_left hw)) (CS_mul_left hw)
private theorem secondFlux_cs (t : ℝ) (p : Smooth) {w : Smooth} (hw : CS w) (i j : Fin 3) : CS (secondFlux t p w i j) :=
  CS_sub (CS_mul_left (CS_D hw i)) (CS_mul_left hw)
private theorem bulk_cs (t : ℝ) (p : Smooth) {w : Smooth} (hw : CS w) (i j : Fin 3) : CS (bulk t p w i j) :=
  CS_sub (CS_add (CS_mul_left (CS_D hw j)) (CS_mul_left hw)) (CS_mul_left hw)

theorem int_pair (t : ℝ) (p w : Smooth) (hw : CS w) (i j : Fin 3) :
    integral (cn 2*symPart t p w i*skewPart t p w j)=integral (bulk t p w i j) := by
  let f := firstFlux t p w i j
  let g := secondFlux t p w i j
  have hf := firstFlux_cs t p hw i j
  have hg := secondFlux_cs t p hw i j
  have e : integral (cn 2*symPart t p w i*skewPart t p w j)=
      integral (D i f+D j g+bulk t p w i j) := by
    exact integral_congr_ae (ae_of_all _ (pointwise_commutator t p w i j))
  rw [e,int_add (CS_add (CS_D hf i) (CS_D hg j)) (bulk_cs t p hw i j),int_add (CS_D hf i) (CS_D hg j)]
  change ((∫ x,D i f x)+(∫ x,D j g x))+_=_
  rw [int_zero_D hf i,int_zero_D hg j,zero_add,zero_add]

/-- The positive commutator for an arbitrary smooth phase; there is no boundary term.
The right hand side keeps each Hessian and bi-Laplacian summand visible. -/
theorem integrated_commutator (t : ℝ) (p w : Smooth) (hw : CS w) :
    2*integral (sym t p w * skew t p w)=integral (total (fun i => total (fun j => bulk t p w i j))) := by
  let f := fun i j => cn 2*symPart t p w i*skewPart t p w j
  have cf (i j) : CS (f i j) := CS_mul_right (CS_mul_left (symPart_cs t p hw i))
  have point (x : V) : (cn 2*(sym t p w * skew t p w)) x=total (fun i => total (f i)) x := by
    simp only [f,sym,skew,total_val,mul_val,cn_val,Fin.sum_univ_three]
    ring
  rw [← int_scale]
  calc
    _ = integral (total (fun i => total (f i))) := integral_congr_ae (ae_of_all _ point)
    _ = ∑ i, ∑ j, integral (f i j) := by
      rw [int_total (fun i => CS_total (cf i))]
      simp_rw [int_total (cf _)]
    _ = ∑ i, ∑ j, integral (bulk t p w i j) := by simp only [f,int_pair t p w hw]
    _ = _ := by
      rw [int_total (fun i => CS_total (bulk_cs t p hw i))]
      simp_rw [int_total (bulk_cs t p hw _)]

#print axioms int_pair
#print axioms integrated_commutator
#print axioms pointwise_commutator
end QSR.FrontCarleman
