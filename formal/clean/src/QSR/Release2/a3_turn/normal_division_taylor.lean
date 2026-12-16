import QSR.TokamakClock
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

noncomputable section
namespace QSR.FrontCramer.NormalDivision
open MeasureTheory Set Filter
open scoped Topology Interval

/-- Taylor polynomial evaluated at 1, based at the moving point t.
The jets are unscaled physical normal derivatives. -/
def jetPoly (j : ℕ) (s t : ℝ) (u : ℕ→ℝ) :=
  ∑ k∈Finset.range (j+1),((1-t)*s)^k/(k.factorial:ℝ)*u k

private theorem moving_deriv (J : ℕ→ℝ→ℝ) (s t : ℝ)
    (ode : ∀ k,HasDerivAt (J k) (s*J (k+1) t) t) (n : ℕ) :
    HasDerivAt (fun v => jetPoly n s v (fun k => J k v))
      (((1-t)*s)^n/(n.factorial:ℝ)*s*J (n+1) t) t := by
  induction n with
  | zero => simpa [jetPoly] using ode 0
  | succ n ih =>
    have hlin : HasDerivAt (fun v : ℝ => (1-v)*s) (-s) t := by
      simpa using (((hasDerivAt_id t).const_sub 1).mul_const s)
    have hpow := ((hasDerivAt_pow (n+1) ((1-t)*s)).comp t hlin).div_const (((n+1).factorial):ℝ)
    have hp := ih.add (hpow.mul (ode (n+1)))
    simp only [jetPoly,Finset.sum_range_succ] at hp ⊢
    convert hp using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring

/-- Fixed-interval Taylor integral with the signed physical flux increment s. -/
theorem physical_taylor (J : ℕ→ℝ→ℝ) (s : ℝ) (n : ℕ)
    (ode : ∀ k,∀ t∈uIcc (0:ℝ) 1,HasDerivAt (J k) (s*J (k+1) t) t) :
    J 0 1=(∑ k∈Finset.range (n+1),s^k/(k.factorial:ℝ)*J k 0)+s^(n+1)*
      ∫ t in (0:ℝ)..1, (1-t)^n/(n.factorial:ℝ)*J (n+1) t := by
  let P := fun t => jetPoly n s t (fun k => J k t)
  let rem := fun t => (1-t)^n/(n.factorial:ℝ)*J (n+1) t
  have der (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt P (s^(n+1)*rem t) t := by
    convert moving_deriv J s t (fun k => ode k t ht) n using 1
    simp only [rem,mul_pow,pow_succ s]
    ring
  have ct : ContinuousOn rem (uIcc (0:ℝ) 1) :=
    (((continuousOn_const.sub continuousOn_id).pow n).div_const _).mul
      (fun t ht => (ode (n+1) t ht).continuousAt.continuousWithinAt)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) der
    ((continuousOn_const.mul ct).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at eq
  have start : P 0=∑ k∈Finset.range (n+1),s^k/(k.factorial:ℝ)*J k 0 := by simp [P,jetPoly]
  have stop : P 1=J 0 1 := by
    simp only [P,jetPoly,sub_self,zero_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · simp
  rw [start,stop] at eq
  linarith

theorem kernel_at_center (n : ℕ) (c : ℝ) :
    ((n+1).factorial:ℝ)*(∫ t in (0:ℝ)..1,(1-t)^n/(n.factorial:ℝ)*c)=c := by
  have change : (∫ t in (0:ℝ)..1,(1-t)^n/(n.factorial:ℝ)*c)=
      ((∫ t in (0:ℝ)..1,t^n)/(n.factorial:ℝ))*c := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1]
    simp
  rw [change,integral_pow,Nat.factorial_succ]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp


#print axioms physical_taylor
#print axioms kernel_at_center
end QSR.FrontCramer.NormalDivision
