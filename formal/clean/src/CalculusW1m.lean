import CompareW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}

theorem OrderW1m.mono {m : ℕ} (h : OrderW1m O x y z n a) (le : m≤n) :
    OrderW1m O x y z m a := by
  induction h with
  | term i j k c mc wt => exact .term i j k c mc (le.trans wt)
  | add _ _ ia ib => exact ia.add ib

theorem OrderW1m.scale (h : OrderW1m O x y z n a) (v : b∈O) :
    OrderW1m O x y z n (a*b) := by
  induction h with
  | term i j k c mc wt =>
    rw [mul_assoc]
    exact .term i j k _ (O.toSubring.mul_mem mc v) wt
  | add _ _ ia ib => rw [add_mul]; exact ia.add ib

theorem OrderW1m.sub (h : OrderW1m O x y z n a) (v : OrderW1m O x y z n b) :
    OrderW1m O x y z n (a-b) := by
  simpa only [mul_neg,mul_one,sub_eq_add_neg] using h.add (v.scale (O.toSubring.neg_mem O.one_mem))

theorem OrderW1m.mul {m : ℕ} (h : OrderW1m O x y z n a) (v : OrderW1m O x y z m b) :
    OrderW1m O x y z (n+m) (a*b) := by
  induction h with
  | add _ _ ia ib => rw [add_mul]; exact ia.add ib
  | term i j k c mc wt =>
    induction v with
    | add _ _ ia ib => rw [mul_add]; exact ia.add ib
    | term p q r d md wu =>
      convert OrderW1m.term (O:=O) (x:=x) (y:=y) (z:=z) (n:=n+m) (i+p) (j+q) (k+r)
        (c*d) (O.toSubring.mul_mem mc md) (by omega) using 1
      rw [pow_add,pow_add,pow_add]
      ring

theorem OrderW1m.zero (O : ValuationSubring K) (x y z : K) (n : ℕ) : OrderW1m O x y z n 0 := by
  simpa only [mul_zero] using OrderW1m.term (O:=O) (x:=x) (y:=y) (z:=z) (n:=n)
    n 0 0 0 O.zero_mem (by omega)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {η : K}

theorem OrderW1m.der (t : OrderW1m O x y z n a) (lg : LogW1e h O η) (ma : a∈intrinsic h) :
    OrderW1m O x y z n (η*δ a) := by
  by_cases e : a=0
  · rw [e,map_zero,mul_zero];exact OrderW1m.zero _ _ _ _ _
  have r := t.scale (lg _ ma)
  rwa [mul_div_cancel₀ _ e] at r

theorem OrderW1m.iter (t : OrderW1m O x y z n a) (lg : LogW1e h O η) (me : η∈intrinsic h)
    (ma : a∈intrinsic h) (j : ℕ) : OrderW1m O x y z n ((fun q => η*δ q)^[j] a) := by
  suffices OrderW1m O x y z n ((fun q => η*δ q)^[j] a) ∧
      ((fun q => η*δ q)^[j] a)∈intrinsic h from this.1
  induction j with
  | zero => exact ⟨t,ma⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.der lg ih.2,mul_mem me (intrinsic_stable h _ ih.2)⟩

end QSR.Integration.Ord.AxisField.Lower
