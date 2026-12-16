import Bound140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

theorem pert_bound140 (c : Base139 O σ) (b : Bound140 O σ s) (p q r t u : Form65) :
    (pert140 p q r t u).eval σ / s ∈ O := by
  have term {a : K} (m : a/s ∈ O) (y : Form65) : a*y.eval σ / s ∈ O := by
    rw [← div_mul_eq_mul_div]
    exact O.mul_mem _ _ m (member131 c.mem y)
  simp only [pert140,Form65.eval,add_div]
  exact O.add_mem _ _ (term b.ha p) (O.add_mem _ _ (term b.hu q)
    (O.add_mem _ _ (term b.hx r) (O.add_mem _ _ (term b.hv t) (term b.hb u))))

theorem gap_small140 (c : Base139 O σ) (b : Bound140 O σ s) {p q r t u v w i y : Form65}
    (hp : p.eval σ/s ∈ O) (hq : q.eval σ/s ∈ O) (hr : r.eval σ/s ∈ O)
    (ht : Reduces O (t.eval σ) 0) (hu : Reduces O (u.eval σ) 0)
    (hv : v.eval σ/s ∈ O) (hw : w.eval σ/s ∈ O) (hi : i.eval σ/s ∈ O)
    (hy : y.eval σ/s ∈ O) :
    Tiny134 O (s^2) ((err139 p q r t u v w i y).eval σ) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have small {a y : K} (h : Reduces O a 0) (m : y / s^2 ∈ O) : Tiny134 O (s^2) (a*y) := by
    unfold Tiny134
    rw [mul_div_assoc]
    simpa only [zero_mul] using h.mul (Reduces.self (⟨_,m⟩ : O))
  have term {a y : K} (h : a/s ∈ O) (m : y / (4*σ 13*s) ∈ O) : Tiny134 O (s^2) (a*y) := by
    have e := c.sz.mul (Reduces.self (⟨_,m⟩ : O))
    have four : (4:K) ∈ O := natCast_mem O.toSubring 4
    have h0 := (Reduces.self (⟨_,four⟩ : O)).mul e
    change Reduces O (4 * (σ 13 * (y/(4*σ 13*s)))) (_ * (0*_)) at h0
    rw [zero_mul,mul_zero,← mul_assoc,← mul_div_assoc,mul_div_mul_left _ _
      (mul_ne_zero (by norm_num) c.nz)] at h0
    unfold Tiny134
    rw [pow_two,← div_mul_div_comm]
    simpa only [mul_zero] using (Reduces.self (⟨_,h⟩ : O)).mul h0
  exact ((term hp b.bU).add ((term hq b.bF).add ((term hr b.bL).add
    ((small ht b.hm).add ((small hu b.hn).add ((term hv b.bX).add
    ((term hw b.bV).add ((term hi b.bB).add (term hy b.bA)))))))))

theorem cmp_small140 (c : Base139 O σ) (b : Bound140 O σ s)
    {p m e : Form65} (test : check138 2 0 (cmp138 1 p m e) = true)
    (he : Tiny134 O (s^2) (e.eval σ)) : Tiny134 O (s^2) (p.eval σ - m.eval σ) := by
  have bz : (σ 9)^2 / s^2 ∈ O := by
    rw [← div_pow]
    exact O.pow_mem b.ha 2
  have e₀ := c.toSide138.sound test
  rw [pow_zero,mul_one] at e₀
  have u : Tiny134 O (s^2) ((cmp138 1 p m e).eval σ) := by
    have t := e₀.mul bz
    unfold Tiny134 at *
    convert t using 1
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ (pow_ne_zero 2 c.ng)]
  change Tiny134 O _ (((1:ℤ):K)*(p.eval σ+((-1:ℤ):K)*m.eval σ)+((-1:ℤ):K)*e.eval σ) at u
  have t := u.add he
  rw [Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,neg_one_mul,
    ← sub_eq_add_neg,sub_add_cancel,← sub_eq_add_neg] at t
  exact t

end QSR.Integration.Ord.AxisField.Lower
