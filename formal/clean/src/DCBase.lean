import QSR.Release2.front_coupling.common_phase
import QSR.Release2.circle_front_linear.circle_inverse

/-! Cartesian scalar estimates with a divergence right hand side. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1600000

abbrev Idx := Fin 3
abbrev Triple := Idx → Smooth

def mass (t : ℝ) (p f : Smooth) : ℝ := weighted t p (square f)
def sumMass (t : ℝ) (p : Smooth) (F : Triple) := ∑ i, mass t p (F i)
def flux (p : Smooth) (t : ℝ) (f : Smooth) (F : Triple) (i : Idx) :=
  square (expScale t p) * f * (D i f - F i)

def Poisson (f : Smooth) (F : Triple) : Prop :=
  ∀ x, lap f x = ∑ i, D i (F i) x

def Small (K : Set V) (f : Smooth) := tsupport f.value ⊆ K

variable {K : Set V} {f g p : Smooth} {F : Triple} {t B : ℝ}

theorem Small.cs (h : Small K f) (k : IsCompact K) : CS f :=
  k.of_isClosed_subset (isClosed_tsupport _) h

theorem Small.diff (h : Small K f) (i : Idx) : Small K (D i f) := by
  intro x hx
  apply h
  by_contra bad
  apply not_mem_tsupport_iff_eventuallyEq.mpr _ hx
  filter_upwards [(not_mem_tsupport_iff_eventuallyEq.mp bad).fderiv (𝕜:=ℝ)] with y hy
  simp [D,TokamakScalarCommutator.cartesianPartial,hy]

theorem Small.add (hf : Small K f) (hg : Small K g) : Small K (f+g) := by
  intro x hx
  by_contra h
  apply not_mem_tsupport_iff_eventuallyEq.mpr _ hx
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (mt (@hf x) h),
      not_mem_tsupport_iff_eventuallyEq.mp (mt (@hg x) h)] with y hy hz
  simp [add_val,hy,hz]

theorem Small.sub (hf : Small K f) (hg : Small K g) : Small K (f-g) := by
  intro x hx
  by_contra h
  apply not_mem_tsupport_iff_eventuallyEq.mpr _ hx
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (mt (@hf x) h),
      not_mem_tsupport_iff_eventuallyEq.mp (mt (@hg x) h)] with y hy hz
  simp [sub_val,hy,hz]

def val (t : ℝ) (p f : Smooth) (x : V) := (expScale t p x * f x)^2

theorem val_cts (t : ℝ) (p f : Smooth) : Continuous (val t p f) :=
  ((expScale t p).regular.continuous.mul f.regular.continuous).pow 2

theorem val_int (t : ℝ) (p : Smooth) (h : CS f) : Integrable (val t p f) volume :=
  (val_cts ..).integrable_of_hasCompactSupport
    ((CS_mul_left (a:=expScale t p) h).comp_left (g:=fun x : ℝ => x^2) (by simp))

theorem mass_eq (t : ℝ) (p f : Smooth) : mass t p f = ∫ x, val t p f x := by
  unfold mass weighted FrontCarleman.integral
  apply integral_congr_ae
  filter_upwards with x
  simp only [val,square,mul_val]
  ring

theorem pos (t : ℝ) (p f : Smooth) : 0 ≤ mass t p f := by
  rw [mass_eq]
  exact integral_nonneg fun _ => sq_nonneg _

theorem sumPos (t : ℝ) (p : Smooth) (F : Triple) : 0 ≤ sumMass t p F :=
  Finset.sum_nonneg fun _ _ => pos ..

theorem mass_add (t : ℝ) (p : Smooth) (hf : CS f) (hg : CS g) :
    mass t p (f+g) ≤ 2*(mass t p f + mass t p g) := by
  simp only [mass_eq]
  rw [← integral_add (val_int t p hf) (val_int t p hg), ← integral_const_mul]
  apply integral_mono (val_int t p (CS_add hf hg)) (((val_int t p hf).add (val_int t p hg)).const_mul _)
  intro x
  simp only [Pi.add_apply,val,add_val]
  nlinarith only [sq_nonneg (expScale t p x * (f x-g x))]

theorem grad_energy (hf : CS f) (hF : ∀ i, CS (F i)) (eq : Poisson f F)
    (bound : ∀ x ∈ tsupport f.value, ∀ i, (D i p x)^2 ≤ B) (t : ℝ) :
    sumMass t p (fun i => D i f) ≤ 2*sumMass t p F + 36*t^2*B*mass t p f := by
  let G := fun i => D i (flux p t f F i)
  have cg (i) : CS (G i) := CS_D (CS_mul_right (CS_mul_left hf)) _
  have ig (i) : Integrable (G i).value volume :=
    (G i).regular.continuous.integrable_of_hasCompactSupport (cg i)
  have zero : (∫ x, ∑ i, G i x) = 0 := by
    rw [integral_finset_sum _ (fun i _ => ig i)]
    exact Finset.sum_eq_zero fun i _ => int_zero_D (CS_mul_right (CS_mul_left hf)) _
  have idn (x : V) :
      ∑ i, G i x = ∑ i, ((expScale t p x)^2 *
        ((D i f x + 2*t*D i p x*f x)*(D i f x-F i x))) := by
    have e := eq x
    simp only [lap,total_val,Fin.sum_univ_three] at e
    simp only [G,flux,Fin.sum_univ_three,D_mul,D_sub,square,mul_val,sub_val,expScale_d]
    linear_combination (expScale t p x)^2 * f x * e
  have point (x : V) (i : Idx) :
      val t p (D i f) x ≤ 2*val t p (F i) x + 12*t^2*B*val t p f x +
       2*((expScale t p x)^2*((D i f x+2*t*D i p x*f x)*(D i f x-F i x))) := by
    have bx : (D i p x)^2*(f x)^2 ≤ B*(f x)^2 := by
      by_cases hx : f x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_right (bound x (subset_tsupport _ hx) i) (sq_nonneg _)
    have alg (a b z : ℝ) :
        a^2 ≤ 2*b^2+12*z^2+2*((a+2*z)*(a-b)) := by
      nlinarith only [sq_nonneg (a-b+2*z),sq_nonneg b,sq_nonneg z]
    have v := mul_le_mul_of_nonneg_left (alg (D i f x) (F i x) (t*D i p x*f x))
      (sq_nonneg (expScale t p x))
    unfold val
    nlinarith only [v,mul_le_mul_of_nonneg_left bx (sq_nonneg (t*expScale t p x))]
  have m (x : V) : (∑ i, val t p (D i f) x) ≤
      2*(∑ i, val t p (F i) x) + 36*t^2*B*val t p f x + 2*(∑ i, G i x) := by
    rw [idn]
    simp only [Fin.sum_univ_three]
    linarith only [point x 0,point x 1,point x 2]
  have r := integral_mono (integrable_finset_sum _ (fun i _ => val_int t p (CS_D hf i)))
    ((((integrable_finset_sum _ (fun i _ => val_int t p (hF i))).const_mul 2).add
      ((val_int t p hf).const_mul (36*t^2*B))).add
      ((integrable_finset_sum _ (fun i _ => ig i)).const_mul 2)) m
  rw [integral_add' (((integrable_finset_sum _ (fun i _ => val_int t p (hF i))).const_mul 2).add
      ((val_int t p hf).const_mul (36*t^2*B))) ((integrable_finset_sum _ (fun i _ => ig i)).const_mul 2),
      integral_add' ((integrable_finset_sum _ (fun i _ => val_int t p (hF i))).const_mul 2)
        ((val_int t p hf).const_mul (36*t^2*B)), integral_const_mul, integral_const_mul,
      integral_const_mul, zero, mul_zero, add_zero,
      integral_finset_sum _ (fun i _ => val_int t p (CS_D hf i)),
      integral_finset_sum _ (fun i _ => val_int t p (hF i))] at r
  simpa only [sumMass,mass_eq] using r

end QSR.DC
