import CalculusW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η : K} {b₁ b₂ : ℕ} {f g : K}
noncomputable def timeW1m (η q : K) := η * δ q

theorem timeAddW1m (η a b : K) : timeW1m η (a+b) = timeW1m η a + timeW1m η b := by
  simp only [timeW1m,map_add,mul_add]

theorem timeMulW1m (η a b : K) :
    timeW1m η (a*b) = timeW1m η a*b + a*timeW1m η b := by
  unfold timeW1m
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem timeSumW1m (η a b : K) (j : ℕ) :
    (timeW1m η)^[j] (a+b) = (timeW1m η)^[j] a + (timeW1m η)^[j] b := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply',ih,timeAddW1m]

noncomputable def CappedW1m (O : ValuationSubring K) (x y z η : K) (n b : ℕ) (f : K) :=
  ∀ j : ℕ, OrderW1m O x y z (min n (b+j)) ((timeW1m η)^[j] f)

theorem CappedW1m.rate (p : CappedW1m O x y z η n b₁ f) :
    CappedW1m O x y z η n (b₁+1) (timeW1m η f) := by
  intro j
  simpa only [Function.iterate_succ_apply,show b₁+(j+1)=b₁+1+j by omega] using p (j+1)

theorem CappedW1m.weaken (p : CappedW1m O x y z η n b₁ f) (le : b₂ ≤ b₁) :
    CappedW1m O x y z η n b₂ f :=
  fun j => (p j).mono (by omega)

theorem CappedW1m.sum (p : CappedW1m O x y z η n b₁ f)
    (q : CappedW1m O x y z η n b₁ g) :
    CappedW1m O x y z η n b₁ (f+g) := by
  intro j
  rw [timeSumW1m]
  exact (p j).add (q j)

theorem CappedW1m.factor (p : CappedW1m O x y z η n b₁ f)
    (g : K) (mg : g∈O) (dg : δ g=0) :
    CappedW1m O x y z η n b₁ (f*g) := by
  have e (j : ℕ) : (timeW1m η)^[j] (f*g)=(timeW1m η)^[j] f*g := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ f,ih,timeMulW1m]
      simp only [timeW1m,dg,mul_zero,add_zero]
  intro j
  rw [e]
  exact (p j).scale mg

theorem CappedW1m.product (p : CappedW1m O x y z η n b₁ f)
    (q : CappedW1m O x y z η n b₂ g) (hn : 0<n) (h₁ : 0<b₁) (h₂ : 0<b₂) :
    CappedW1m O x y z η (n+1) (b₁+b₂) (f*g) := by
  intro j
  induction j generalizing b₁ b₂ f g with
  | zero => exact ((p 0).mul (q 0)).mono (by omega)
  | succ j ih =>
    rw [Function.iterate_succ_apply,timeMulW1m,timeSumW1m]
    exact ((ih p.rate q (by omega) h₂).mono (by omega)).add
      ((ih p q.rate h₁ (by omega)).mono (by omega))

end QSR.Integration.Ord.AxisField.Lower
