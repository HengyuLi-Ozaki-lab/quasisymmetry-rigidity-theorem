import MixedBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ R S : K} {a b j k m n : ℕ}
variable {u v x y : K} {p q : Raw}
theorem Bound.eval (c : Bound O σ ρ R S) (t : Tape) (h : (readM n t).ok=true) :
    Tiny134 O (ρ^n*(R^2*S)) (t.exact.eval σ-(readM n t).body.meaning σ) ∧
      (readM n t).body.cap (readM n t).deg := by
  induction t with
  | term p =>
    change p.code.ok=true at h
    refine ⟨?_,(Form65.code_spec σ p h).2.1⟩
    change Tiny134 O _ (p.eval σ-p.code.p.meaning σ)
    rw [form_code131 _ _ h,sub_self]
    exact Tiny134.zero140 _ _
  | pair p q =>
    change (p.code.ok && q.code.ok && decide (p.code.b+q.code.b<65536))=true at h
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp h₀
    have r := c.window n (Form65.code_spec σ p hp).2.1
      (Form65.code_spec σ q hq).2.1 (of_decide_eq_true h₁)
    rw [form_code131 _ _ hp,form_code131 _ _ hq] at r
    exact r
  | add x y hx hy =>
    obtain ⟨tx,kx⟩ := hx (Bool.and_eq_true_iff.mp h).1
    obtain ⟨ty,ky⟩ := hy (Bool.and_eq_true_iff.mp h).2
    refine ⟨?_,Raw.plus_cap (kx.mono (le_max_left _ _)) (ky.mono (le_max_right _ _))⟩
    change Tiny134 O _ (x.exact.eval σ+y.exact.eval σ-
      ((readM n x).body.plus (readM n y).body).meaning σ)
    rw [Raw.plus_spec,add_sub_add_comm]
    exact tx.add ty
  | sub x y hx hy =>
    obtain ⟨s,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨tx,kx⟩ := hx (Bool.and_eq_true_iff.mp s).1
    obtain ⟨ty,ky⟩ := hy (Bool.and_eq_true_iff.mp s).2
    have l : 0+(readM n y).deg<65536 := by rw [zero_add];exact of_decide_eq_true hb
    obtain ⟨eq,k⟩ := Raw.times_spec σ good_zero (-1) ky l
    rw [zero_add] at k
    refine ⟨?_,Raw.plus_cap (kx.mono (le_max_left _ _)) (k.mono (le_max_right _ _))⟩
    change Tiny134 O _ ((subHW1j x.exact y.exact).eval σ-
      ((readM n x).body.plus (Raw.times 0 (-1) (readM n y).body)).meaning σ)
    rw [subHW1j_eval,Raw.plus_spec,eq,value_zero,Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,
      ←sub_eq_add_neg,sub_sub_sub_comm]
    exact tx.sub ty


theorem Bound.sound (c : Bound O σ ρ R S) {t : Tape}
    (h : cleanM n t=true) : Tiny134 O (ρ^n*(R^2*S)) (t.exact.eval σ) := by
  obtain ⟨ok,zero⟩ := Bool.and_eq_true_iff.mp h
  have e := c.eraseEmpty zero
  rw [pow_zero,one_mul] at e
  have q := (c.eval t ok).1.add e
  rwa [sub_add_cancel] at q

theorem Bound.pull (c : Bound O σ ρ R S) {t : Tape} {x f : Form65}
    (test : verifyM n x f t=true) (m : f.eval σ/σ 9∈O) :
    Tiny134 O (σ 9*(ρ^n*(R^2*S))) (x.eval σ-f.eval σ*t.exact.eval σ) := by
  simp only [verifyM,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨a,b⟩,u⟩,d⟩,ok⟩ := test
  obtain ⟨v,cap⟩ := c.eval t u
  obtain ⟨e,l⟩ := Raw.fast_spec σ (Form65.code_spec σ f b).2.1 cap d
  obtain ⟨e',_⟩ := Raw.times_spec σ good_zero (-1) l (by rw [zero_add];exact d)
  have h := c.eraseEmpty ok
  rw [pow_one,outerM,Raw.plus_spec,e',e,Int.cast_neg,Int.cast_one,value_zero,mul_one,
    neg_one_mul,←sub_eq_add_neg,form_code131 _ _ a,form_code131 _ _ b] at h
  have w := v.mul m
  unfold Tiny134 at w
  rw [div_mul_eq_mul_div,div_div] at w
  have z := h.sub w
  rw [mul_sub,sub_sub_sub_cancel_right] at z
  exact z

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
