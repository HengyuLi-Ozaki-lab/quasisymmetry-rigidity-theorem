import FormsW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

structure BoundW4a (O : ValuationSubring K) (σ : ℕ → K) (s : K) : Prop extends
    Bound140 O σ (σ 9) where
  cor : Corrected141 O σ
  bm : varM139.eval σ/s ∈ O
  bn : varN139.eval σ/s ∈ O
  bs : (σ 9)^2 * σ 13/s ∈ O

theorem tinyProductW4a {p q : K} (e : Tiny134 O p x) (m : y/q ∈ O) :
    Tiny134 O (p*q) (x*y) := by
  unfold Tiny134 at *
  rw [← div_mul_div_comm]
  simpa only [zero_mul] using e.mul (Reduces.self (⟨_,m⟩ : O))

theorem smallW4a (e : Reduces O x 0) (m : y/s ∈ O) : Tiny134 O s (x*y) := by
  unfold Tiny134
  rw [mul_div_assoc]
  simpa only [zero_mul] using e.mul (Reduces.self (⟨_,m⟩ : O))

theorem drop4W4a (_c : Base139 O σ) (m : y/(4*σ 13*σ 9) ∈ O) :
    y/(σ 13*σ 9) ∈ O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have h := O.mul_mem _ _ (show (4:K) ∈ O from natCast_mem O.toSubring 4) m
  rwa [mul_assoc,← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (4:K) ≠ 0)] at h

theorem pertW4a (c : Base139 O σ) (b : BoundW4a O σ s)
    {p r t u : Form65} (q : Form65)
    (hp : Reduces O (p.eval σ) 0) (hr : Reduces O (r.eval σ) 0)
    (ht : Reduces O (t.eval σ) 0) (hu : Reduces O (u.eval σ) 0) :
    Tiny134 O (σ 9) ((pert140 p q r t u).eval σ) := by
  have mid : Tiny134 O (σ 9) (varU139.eval σ) := by
    -- multiplying the matching denominator recovers varU / A
    have d0 := c.sz.mul (Reduces.self (⟨_,drop4W4a c b.bU⟩ : O))
    rw [zero_mul,← mul_div_assoc,mul_div_mul_left _ _ c.nz] at d0
    exact d0
  have term {a : K} {f : Form65} (m : a/σ 9 ∈ O) (e : Reduces O (f.eval σ) 0) :
      Tiny134 O (σ 9) (a*f.eval σ) := by
    rw [mul_comm a (f.eval σ)]
    exact smallW4a e m
  have uq := mid.mul (member131 c.mem q)
  rw [mul_comm] at uq
  exact (term b.ha hp).add (uq.add ((term b.hx hr).add ((term b.hv ht).add (term b.hb hu))))

theorem voidW4a (O : ValuationSubring K) (σ : ℕ → K) :
    Reduces O ((Form65.lit 0).eval σ) 0 := by
  change Reduces O ((0:ℤ):K) 0
  rw [Int.cast_zero]
  exact Reduces.zero O

theorem emptyW4a (O : ValuationSubring K) (σ : ℕ → K) :
    Tiny134 O (σ 9) ((Form65.lit 0).eval σ) := by
  change Tiny134 O _ ((0:ℤ):K)
  rw [Int.cast_zero]
  exact Tiny134.zero140 O _

theorem gapW4a (c : Base139 O σ) (b : BoundW4a O σ s)
    {p q r m n t u v w g h j : Form65}
    (hp : Tiny134 O (σ 9) (p.eval σ)) (hq : Tiny134 O (σ 9) (q.eval σ))
    (hr : Tiny134 O (σ 9) (r.eval σ))
    (hm : Reduces O (m.eval σ) 0) (hn : Reduces O (n.eval σ) 0)
    (ht : Tiny134 O (σ 9) (t.eval σ)) (hu : Tiny134 O (σ 9) (u.eval σ))
    (hv : Tiny134 O (σ 9) (v.eval σ)) (hw : Tiny134 O (σ 9) (w.eval σ))
    (hg : g.eval σ/σ 9 ∈ O) (hh : h.eval σ/σ 9 ∈ O) (hj : j.eval σ/σ 9 ∈ O) :
    Tiny134 O s ((Form65.add (err139 p q r m n t u v w) (deltaW4a g h j)).eval σ) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ns := mul_ne_zero (pow_ne_zero 2 c.ng) c.nz
  have term {a y : K} (e : Tiny134 O (σ 9) a) (m : y/(4*σ 13*σ 9) ∈ O) :
      Tiny134 O s (a*y) := by
    apply shift141 ns b.bs
    have c0 := tinyProductW4a e (drop4W4a c m)
    convert c0 using 1
    ring
  have delta {a y : K} (m : a/σ 9 ∈ O) (e : Tiny134 O (4*σ 13*σ 9) y) :
      Tiny134 O s (a*y) := by
    apply shift141 ns b.bs
    have t0 : Tiny134 O (σ 13*σ 9) y := by
      rw [mul_assoc] at e
      exact e.drop (show (4:K) ∈ O from natCast_mem O.toSubring 4) (by norm_num)
    rw [mul_comm a y]
    convert tinyProductW4a t0 m using 1
    ring
  obtain ⟨_,eU,eF,eL⟩ := b.cor
  have xU : Tiny134 O (4*σ 13*σ 9) (delUW4a.eval σ) := by
    convert eU using 1
    simp only [delUW4a,Form65.eval]
    push_cast
    ring
  have xF : Tiny134 O (4*σ 13*σ 9) (delFW4a.eval σ) := by
    convert eF using 1
    simp only [delFW4a,Form65.eval]
    push_cast
    ring
  have xL : Tiny134 O (4*σ 13*σ 9) (delLW4a.eval σ) := by
    convert eL using 1
    simp only [delLW4a,Form65.eval]
    push_cast
    ring
  exact ((term hp b.bU).add ((term hq b.bF).add ((term hr b.bL).add
    ((smallW4a hm b.bm).add ((smallW4a hn b.bn).add ((term ht b.bX).add
    ((term hu b.bV).add ((term hv b.bB).add (term hw b.bA))))))))).add
      ((delta hg xU).add ((delta hh xF).add (delta hj xL)))

theorem cmpW4a (c : Base139 O σ) (b : BoundW4a O σ s)
    {p m e : Form65} (test : check138 2 1 (cmp138 1 p m e) = true)
    (he : Tiny134 O s (e.eval σ)) : Tiny134 O s (p.eval σ - m.eval σ) := by
  have t := c.toSide138.sound test
  rw [pow_one] at t
  have u := shift141 (mul_ne_zero (pow_ne_zero 2 c.ng) c.nz) b.bs t
  change Tiny134 O s (((1:ℤ):K)*(p.eval σ+((-1:ℤ):K)*m.eval σ)+((-1:ℤ):K)*e.eval σ) at u
  have z := u.add he
  rw [Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,neg_one_mul,
    ← sub_eq_add_neg,sub_add_cancel,← sub_eq_add_neg] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower
