import GradeN1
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

theorem recN1 (ini : OrderW1m O x y z p f) (hi : i ≤ p)
    (step : ∀ r, PrefixN1 O x y z η d i p q r f →
      OrderW1m O x y z (rankN1 d i p q (r+1)) ((timeW1m η)^[r] (timeW1m η f))) :
    GradeN1 O x y z η d i p q f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ini.mono (by unfold rankN1;omega)
    | succ r =>
      rw [Function.iterate_succ_apply]
      exact step r (fun j l => ih j (by omega))

theorem linearN1 (ini : OrderW1m O x y z p f) (hi : i ≤ p)
    (dg : GradeN1 O x y z η d 1 1 0 g) (eq : timeW1m η f=g*f) :
    GradeN1 O x y z η d i p 0 f := by
  apply recN1 ini hi
  intro r a
  rw [eq]
  exact (((dg.cut r).mul a) r le_rfl).mono (by unfold rankN1;omega)

theorem GradeN1.num (a : GradeN1 O x y z η d i p q f) (n : ℕ) :
    GradeN1 O x y z η d i p q ((n:K)*f) := by
  rw [mul_comm]
  exact a.scale (natCast_mem O.toSubring n) (Derivation.map_natCast δ n)

theorem GradeN1.neg (a : GradeN1 O x y z η d i p q f) :
    GradeN1 O x y z η d i p q (-f) := by
  simpa only [mul_neg,mul_one] using a.scale (O.toSubring.neg_mem O.one_mem)
    (by rw [map_neg,show δ 1=0 by simp,neg_zero])

theorem wN1 (h : w∈O) (he : GradeN1 O x y z η d 2 4 0 η)
    (hg : GradeN1 O x y z η d 0 0 0 g) (eq : timeW1m η w+2=η*(g-w^2)) :
    GradeN1 O x y z η d 0 0 1 w ∧ GradeN1 O x y z η d 2 4 2 (timeW1m η w+2) := by
  have e : timeW1m η w=η*g-η*(w*w)-2 := by linear_combination eq
  have c : GradeN1 O x y z η d 0 0 0 2 :=
    constN1 _ _ _ _ _ (natCast_mem O.toSubring 2) (derivative_numeral δ 2)
  have lo : GradeN1 O x y z η d 0 0 1 w := by
    apply recN1 (baseN1 x y z h) le_rfl
    intro r a
    rw [e,timeMinusN1,timeMinusN1]
    exact (((he.mul hg r).mono (by unfold rankN1;omega)).sub
      ((((he.cut r).mul (a.mul a)) r le_rfl).mono (by unfold rankN1;omega))).sub
        ((c r).mono (by unfold rankN1;omega))
  refine ⟨lo,?_⟩
  rw [eq,mul_sub,sq]
  exact ((he.mul hg).lower (by decide) (by decide)).sub (he.mul (lo.mul lo))

theorem scaledN1 (η c f g : K) (n : ℕ) (hc : timeW1m η c=g*c) :
    c * η^(n+1) * δ^[n+1] f =
    timeW1m η (c * η^n * δ^[n] f) - (g+(n:K)*δ η)*(c*η^n*δ^[n] f) := by
  rw [Function.iterate_succ_apply',timeMulW1m,timeMulW1m,hc,timePowW1m]
  cases n with
  | zero => simp only [Nat.cast_zero,timeW1m];ring
  | succ n => rw [Nat.succ_sub_one];unfold timeW1m;ring

theorem shiftN1 (a : GradeN1 O x y z η d i p q f) (b : GradeN1 O x y z η d 1 1 0 g) :
    GradeN1 O x y z η d i (p+1) q (timeW1m η f - g*f) :=
  a.rate.sub ((b.mul a).lower (by omega) (by omega))

theorem kjetN1 {c : K} (he : GradeN1 O x y z η d 1 1 0 (δ η))
    (hg : GradeN1 O x y z η d 1 1 0 g) (hc : timeW1m η c=g*c)
    (ini : GradeN1 O x y z η d 1 1 0 (c * η^1 * δ^[1] f)) (n : ℕ) :
    GradeN1 O x y z η d 1 (n+1) 0 (c * η^(n+1) * δ^[n+1] f) := by
  induction n with
  | zero => exact ini
  | succ n ih =>
    rw [scaledN1 _ _ _ _ (n+1) hc]
    exact shiftN1 ih (hg.add (he.num _))

theorem wjetN1 (he : GradeN1 O x y z η d 1 1 0 (δ η))
    (hw : GradeN1 O x y z η d 0 0 1 w)
    (hg : GradeN1 O x y z η d 2 4 2 (timeW1m η w+2)) (n : ℕ) :
    GradeN1 O x y z η d 1 (n+2) 1 (η^(n+2) * δ^[n+2] w) := by
  have eq (j : ℕ) : η^(j+1)*δ^[j+1] w =
      timeW1m η (η^j*δ^[j] w) - (j:K)*δ η*(η^j*δ^[j] w) := by
    simpa only [one_mul,zero_add] using scaledN1 η 1 w 0 j
      (by simp only [timeW1m,show δ 1=0 by simp,mul_zero,zero_mul])
  induction n with
  | zero =>
    rw [eq 1,pow_one, Function.iterate_one,Nat.cast_one,one_mul]
    rw [show η * δ w=timeW1m η w from rfl]
    have f := hg.rate
    rw [timeAddW1m,litW1m,add_zero] at f
    exact (f.lower (by decide) (by decide)).sub (he.mul hw.rate)
  | succ n ih =>
    rw [eq (n+2)]
    exact shiftN1 ih (he.num _)

end QSR.Integration.Ord.AxisField.Lower
