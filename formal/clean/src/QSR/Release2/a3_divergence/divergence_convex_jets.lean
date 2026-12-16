import QSR.Release2.a3_divergence.divergence_ops
import QSR.Release2.a3_product.poisson

/-! Exact physical coefficient identities for exponential convexification. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.ProductPhase

private theorem extSmooth {f g : Smooth} (h : ∀ x : V,f x=g x) : f=g :=
  (Smooth.mk.injEq ..).mpr (funext h)

theorem agrad_exp (A : MatrixField) (S : Smooth) (lam : ℝ) (i : Fin 3) :
    aGrad A (expScale (-lam) S) i=cn (-lam)*expScale (-lam) S*aGrad A S i := by
  apply extSmooth; intro x
  simp only [aGrad,total_val,mul_val,cn_val,expScale_d,Fin.sum_univ_three]
  ring

theorem b_exp (A : MatrixField) (S : Smooth) (lam : ℝ) :
    let φ := expScale (-lam) S
    phaseB A φ=cn (lam^2)*φ*φ*phaseB A S := by
  dsimp only
  apply extSmooth; intro x
  simp only [phaseB,energy,along,total_val,agrad_exp,mul_val,cn_val,expScale_d,Fin.sum_univ_three]
  ring

theorem rate_exp (A : MatrixField) (S : Smooth) (lam : ℝ) (x : V) :
    let φ := expScale (-lam) S
    rateB A φ x=2*lam^4*(φ x)^3*(phaseB A S x)^2 - lam^3*(φ x)^3*rateB A S x := by
  dsimp only
  simp only [rateB,along,total_val,agrad_exp,b_exp,D_mul,mul_val,cn_val,D_cn,expScale_d,Fin.sum_univ_three]
  rw [show phaseB A S x=∑ i,aGrad A S i x * D i S x by simp [phaseB,energy,along,total_val,mul_val],Fin.sum_univ_three]
  ring

private theorem cross_swap (A : MatrixField) (hs : Symmetric A) (S w : Smooth) (x : V) :
    along (aGrad A w) S x=along (aGrad A S) w x := by
  simp only [along,aGrad,total_val,mul_val,Fin.sum_univ_three,hs 1 0,hs 2 0,hs 2 1]
  ring

theorem bulk_exp (A : MatrixField) (hs : Symmetric A) (S w : Smooth) (lam : ℝ) (x : V) :
    let φ := expScale (-lam) S
    gradBulk A φ w x=4*lam^2*φ x*(along (aGrad A S) w x)^2-lam*φ x*gradBulk A S w x := by
  dsimp only
  let φ := expScale (-lam) S
  have tw : twist A φ w x=lam^2*φ x*(along (aGrad A w) S x)*(along (aGrad A S) w x)-
      lam*φ x*twist A S w x := by
    simp only [φ,twist,along,total_val,agrad_exp,D_mul,mul_val,cn_val,expScale_d,D_cn,Fin.sum_univ_three]
    ring
  have da : driftA A φ w x= -lam*φ x*driftA A S w x := by
    simp only [φ,driftA,along,total_val,agrad_exp,mul_val,cn_val,Fin.sum_univ_three]
    ring
  change gradBulk A φ w x=_
  simp only [gradBulk,sub_val,mul_val,cn_val,tw,da,cross_swap A hs S w x]
  dsimp only [φ]
  ring

private def quad (a : Fin 3→Fin 3→ℝ) (v : V) := ∑ i,∑ j,a i j*v i*v j
private def mag (a : Fin 3→Fin 3→ℝ) := ∑ i,∑ j,|a i j|

private theorem quad_upper (a : Fin 3→Fin 3→ℝ) (v : V) : quad a v≤mag a*normSq v := by
  have b (i : Fin 3) : v i^2≤normSq v :=
    Finset.single_le_sum (f:=fun j => v j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have mid (i j : Fin 3) : |v i| *|v j|≤normSq v := by
    nlinarith only [b i,b j,sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
  simp only [quad,mag,Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  calc a i j*v i*v j ≤ |a i j*v i*v j| := le_abs_self _
       _ ≤ |a i j| * normSq v := by rw [abs_mul,abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (mid i j) (abs_nonneg _)

private def bulkCoeff (A : MatrixField) (S : Smooth) (j k : Fin 3) : Smooth :=
  cn 4*total (fun i => A i j*D i (aGrad A S k)) - cn 2*along (aGrad A S) (A j k)
def bulkSize (A : MatrixField) (S : Smooth) (x : V) : ℝ :=
  mag (fun j k => bulkCoeff A S j k x)

theorem bulkSize_continuous (A : MatrixField) (S : Smooth) : Continuous (bulkSize A S) :=
  continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ => (bulkCoeff A S i j).regular.continuous.abs

theorem bulk_upper (A : MatrixField) (S w : Smooth) (x : V) :
    gradBulk A S w x≤bulkSize A S x*gradSq w x := by
  have gr : gradSq w x=normSq (normal w x) := by simp [gradSq,gradProd,total_val,mul_val,normSq,normal,pow_two]
  rw [gr]
  apply le_trans _ (quad_upper (fun i j => bulkCoeff A S i j x) (normal w x))
  apply le_of_eq
  simp only [gradBulk,twist,driftA,sub_val,mul_val,cn_val,quad,normal,total_val,bulkCoeff]
  simp only [aGrad,total_val,mul_val,Fin.sum_univ_three]
  ring

theorem energy_principal (A : MatrixField) (w : Smooth) (x : V) :
    energy A w x=principal A x (normal w x) := by
  simp only [energy,along,total_val,mul_val,aGrad,principal,dot,action,normal,Fin.sum_univ_three]
  ring

/-- Positivity of a real symmetric matrix at the center with an explicit coercivity
constant persists nearby, uniformly in every covector. -/
theorem local_coercive (A : MatrixField) {y : V} {k : ℝ} (kp : 0<k)
    (atY : ∀ v : V,k*normSq v≤principal A y v) :
    ∀ᶠ x in nhds y, ∀ v : V,(k/2)*normSq v≤principal A x v := by
  let diff (x : V) := mag (fun i j => A i j y-A i j x)
  have continuous : Continuous diff := continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ =>
    (continuous_const.sub (A i j).regular.continuous).abs
  have zero : diff y=0 := by simp [diff,mag]
  have near : ∀ᶠ x in nhds y,diff x<k/2 := continuous.continuousAt.eventually_lt continuousAt_const (zero ▸ half_pos kp)
  filter_upwards [near] with x hx
  intro v
  have qi : principal A y v-principal A x v = quad (fun i j => A i j y-A i j x) v := by
    simp only [principal,dot,action,quad,Fin.sum_univ_three]; ring
  have b := quad_upper (fun i j => A i j y-A i j x) v
  rw [←qi] at b
  change principal A y v-principal A x v≤diff x*normSq v at b
  linarith only [atY v,b,mul_le_mul_of_nonneg_right hx.le (normSq_pos v)]

#print axioms rate_exp
#print axioms bulk_exp
#print axioms bulk_upper
#print axioms local_coercive
end QSR.Divergence
