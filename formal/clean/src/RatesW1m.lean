import TimeW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w : K}
noncomputable def RatesW1m (O : ValuationSubring K) (x y z η : K) : Prop :=
  ∀ n : ℕ, 1≤n → n<7 → CappedW1m O x y z η n 1 x → CappedW1m O x y z η n 1 y →
    CappedW1m O x y z η (n+1) 4 (errorXW1m x y η) ∧
    CappedW1m O x y z η (n+1) 4 (errorYW1m x y η)

theorem liftCapW1m {f : K} (h : OrderW1m O x y z 1 f)
    (q : CappedW1m O x y z η (n+1) 2 (timeW1m η f)) :
    CappedW1m O x y z η (n+1) 1 f := by
  intro j
  cases j with
  | zero => exact h.mono (by omega)
  | succ j =>
    rw [Function.iterate_succ_apply]
    exact (q j).mono (by omega)

theorem improveW1m (r : RatesW1m O x y z η) (c : 1≤n) (u : n<7)
    (p : CappedW1m O x y z η n 1 x) (q : CappedW1m O x y z η n 1 y) :
    CappedW1m O x y z η (n+1) 1 x ∧ CappedW1m O x y z η (n+1) 1 y := by
  have xx := p.product p c one_pos one_pos
  have xy := p.product q c one_pos one_pos
  have yy := q.product q c one_pos one_pos
  obtain ⟨left,right⟩ := r n c u p q
  constructor
  · apply liftCapW1m (xmemW1m _ _ _ _)
    have a := xx.factor 6 (natCast_mem O.toSubring 6) (derivative_numeral δ 6)
    have b := xy.factor (-7) (O.toSubring.neg_mem (natCast_mem O.toSubring 7))
      (by rw [map_neg,derivative_numeral δ 7,neg_zero])
    have d := yy.factor 8 (natCast_mem O.toSubring 8) (derivative_numeral δ 8)
    convert ((a.sum b).sum d).sum (left.weaken (show 2≤4 by decide)) using 1
    unfold errorXW1m speedXW1m
    ring
  · apply liftCapW1m (ymemW1m _ _ _ _)
    have b := xy.factor 4 (natCast_mem O.toSubring 4) (derivative_numeral δ 4)
    have d := yy.factor (-3) (O.toSubring.neg_mem (natCast_mem O.toSubring 3))
      (by rw [map_neg,derivative_numeral δ 3,neg_zero])
    convert (b.sum d).sum (right.weaken (show 2≤4 by decide)) using 1
    unfold errorYW1m speedYW1m
    ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {h : Ready u m}

theorem reachW1m (lg : LogW1e h O η) (me : η∈intrinsic h)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (r : RatesW1m O x y z η) :
    (CappedW1m O x y z η 7 1 x ∧ CappedW1m O x y z η 7 1 y) ∧
    CappedW1m O x y z η 7 4 (errorXW1m x y η) ∧ CappedW1m O x y z η 7 4 (errorYW1m x y η) := by
  have step (k : ℕ) (s : k<7) :
      CappedW1m O x y z η (k+1) 1 x ∧ CappedW1m O x y z η (k+1) 1 y := by
    induction k with
    | zero =>
      exact ⟨fun j => ((xmemW1m O x y z).iter lg me mx j).mono (by omega),
        fun j => ((ymemW1m O x y z).iter lg me my j).mono (by omega)⟩
    | succ k ih =>
      obtain ⟨i,j⟩ := ih (by omega)
      exact improveW1m r (by omega) s i j
  obtain ⟨i,j⟩ := step 5 (by decide)
  exact ⟨step 6 (by decide),r 6 (by decide) (by decide) i j⟩

end QSR.Integration.Ord.AxisField.Lower
