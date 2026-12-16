import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w f g : K} {d i j p q t r s u : ℕ}

noncomputable def rankN1 (d i p q n : ℕ) := min (d+i) (max i (p+n-q))

def PrefixN1 (O : ValuationSubring K) (x y z η : K) (d i p q r : ℕ) (f : K) :=
  ∀ n ≤ r, OrderW1m O x y z (rankN1 d i p q n) ((timeW1m η)^[n] f)

def GradeN1 (O : ValuationSubring K) (x y z η : K) (d i p q : ℕ) (f : K) :=
  ∀ n, OrderW1m O x y z (rankN1 d i p q n) ((timeW1m η)^[n] f)

theorem GradeN1.cut (a : GradeN1 O x y z η d i p q f) (r : ℕ) :
    PrefixN1 O x y z η d i p q r f := fun n _ => a n

theorem PrefixN1.shorten (a : PrefixN1 O x y z η d i p q (r+1) f) :
    PrefixN1 O x y z η d i p q r f := fun n l => a n (by omega)

theorem PrefixN1.rate (a : PrefixN1 O x y z η d i p q (r+1) f) :
    PrefixN1 O x y z η d i (p+1) q r (timeW1m η f) := by
  intro n hn
  rw [← Function.iterate_succ_apply]
  exact (a (n+1) (by omega)).mono (by unfold rankN1; omega)

theorem rankAddN1 (d i p q j s t : ℕ) :
    rankN1 d (i+j) (p+s) (q+t) 0 ≤ rankN1 d i p q 0 + rankN1 d j s t 0 := by
  unfold rankN1
  omega

theorem PrefixN1.mul (a : PrefixN1 O x y z η d i p q r f)
    (b : PrefixN1 O x y z η d j s t r g) :
    PrefixN1 O x y z η d (i+j) (p+s) (q+t) r (f*g) := by
  intro n hn
  induction n generalizing p s f g r with
  | zero => exact ((a 0 hn).mul (b 0 hn)).mono (rankAddN1 ..)
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Function.iterate_succ_apply,timeMulW1m,timeSumW1m]
      exact ((ih a.rate b.shorten (by omega)).mono (by unfold rankN1;omega)).add
        ((ih a.shorten b.rate (by omega)).mono (by unfold rankN1;omega))

theorem GradeN1.mul (a : GradeN1 O x y z η d i p q f) (b : GradeN1 O x y z η d j s t g) :
    GradeN1 O x y z η d (i+j) (p+s) (q+t) (f*g) :=
  fun n => ((a.cut n).mul (b.cut n)) n le_rfl

theorem GradeN1.rate (a : GradeN1 O x y z η d i p q f) :
    GradeN1 O x y z η d i (p+1) q (timeW1m η f) :=
  fun n => (a.cut (n+1)).rate n le_rfl

theorem GradeN1.lower (a : GradeN1 O x y z η d i p q f)
    (l : j ≤ i) (m : s+q ≤ p+t) : GradeN1 O x y z η d j s t f :=
  fun n => (a n).mono (by unfold rankN1;omega)

theorem GradeN1.add (a : GradeN1 O x y z η d i p q f) (b : GradeN1 O x y z η d i p q g) :
    GradeN1 O x y z η d i p q (f+g) := by
  intro n
  rw [timeSumW1m]
  exact (a n).add (b n)

theorem timeMinusN1 (η f g : K) (n : ℕ) :
    (timeW1m η)^[n] (f-g) = (timeW1m η)^[n] f - (timeW1m η)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,timeSubW1m]

theorem GradeN1.sub (a : GradeN1 O x y z η d i p q f) (b : GradeN1 O x y z η d i p q g) :
    GradeN1 O x y z η d i p q (f-g) := by
  intro n
  rw [timeMinusN1]
  exact (a n).sub (b n)

theorem baseN1 (x y z : K) (a : f∈O) : OrderW1m O x y z 0 f := by
  simpa using OrderW1m.term (O:=O) (x:=x) (y:=y) (z:=z) (n:=0) 0 0 0 f a (by decide)

theorem constN1 (x y z η : K) (d : ℕ) (a : f∈O) (b : δ f=0) :
    GradeN1 O x y z η d 0 0 0 f := by
  intro n
  cases n with
  | zero => exact (baseN1 x y z a).mono (by unfold rankN1;omega)
  | succ n =>
    rw [Function.iterate_succ_apply, timeW1m,b,mul_zero, Function.iterate_fixed
      (show timeW1m η 0=0 by rw [timeW1m,map_zero,mul_zero])]
    exact OrderW1m.zero .. 

theorem GradeN1.scale (a : GradeN1 O x y z η d i p q f) (m : g∈O) (e : δ g=0) :
    GradeN1 O x y z η d i p q (f*g) := a.mul (constN1 _ _ _ _ d m e)

theorem GradeN1.pow (a : GradeN1 O x y z η d i p q f) (n : ℕ) :
    GradeN1 O x y z η d (i*n) (p*n) (q*n) (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact constN1 _ _ _ _ d O.one_mem (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul a

theorem GradeN1.cap (a : GradeN1 O x y z η d i p q f) (l : n ≤ d+i) (m : s+q ≤ p) :
    CappedW1m O x y z η n s f := fun j => (a j).mono (by unfold rankN1;omega)

theorem CappedW1m.grade (a : CappedW1m O x y z η n p f) (l : d+i ≤ n) (m : i ≤ p) :
    GradeN1 O x y z η d i p 0 f := fun j => (a j).mono (by unfold rankN1;omega)

end QSR.Integration.Ord.AxisField.Lower
