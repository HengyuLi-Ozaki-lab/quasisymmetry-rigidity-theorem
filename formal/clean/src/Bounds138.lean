import Forms138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s x y : K}

structure Base138 (O : ValuationSubring K) (σ : ℕ → K) : Prop extends Side138 O σ where
  gv : Reduces O (σ 1) (-2)
  xv : Reduces O (σ 12) (-1/2)
  vv : Reduces O (σ 14) 0
  uv : Reduces O (σ 15) 0

structure Bound138 (O : ValuationSubring K) (σ : ℕ → K) (s : K) : Prop where
  bx : varX138.eval σ / s ∈ O
  bv : varV138.eval σ / s ∈ O
  bu : varU138.eval σ / s ∈ O
  bf : varF138.eval σ / s ∈ O
  bl : varL138.eval σ / s ∈ O
  by₀ : varY138.eval σ / s ∈ O
  bz : varZ138.eval σ / s ∈ O

theorem noise_zero138 (co : ConstantsIn O) (c : Base138 O σ) (p q r t u v : Form65) :
    Reduces O ((noise138 p q r t u v).eval σ) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have x0 : Reduces O (X136.eval σ) 0 := by
    convert (coef136 co 1).add ((coef136 co 2).mul c.xv) using 1
    norm_num
  have g0 : Reduces O (σ 1+((2:ℤ):K)) 0 := by
    convert c.gv.add (coef136 co 2) using 1
    norm_num
  have term {a : K} (h : Reduces O a 0) (f : Form65) : Reduces O (a*f.eval σ) 0 := by
    simpa only [zero_mul] using h.mul (Reduces.self (⟨_,member131 c.mem f⟩ : O))
  have e := (term c.sz p).add ((term c.sa q).add ((term c.vv r).add
     ((term c.uv t).add ((term x0 u).add (term g0 v)))))
  simp only [zero_add] at e
  exact e

theorem gap_small138 (b : Bound138 O σ s) {p q r t u v w : Form65}
    (hp : Reduces O (p.eval σ) 0) (hq : Reduces O (q.eval σ) 0)
    (hr : Reduces O (r.eval σ) 0) (ht : Reduces O (t.eval σ) 0)
    (hu : Reduces O (u.eval σ) 0) (hv : Reduces O (v.eval σ) 0)
    (hw : Reduces O (w.eval σ) 0) :
    Tiny134 O s ((err138 p q r t u v w).eval σ) := by
  have term {a y : K} (h : Reduces O a 0) (m : y / s ∈ O) : Tiny134 O s (a*y) := by
    unfold Tiny134
    rw [mul_div_assoc]
    simpa only [zero_mul] using h.mul (Reduces.self (⟨_,m⟩ : O))
  exact (term hp b.bx).add ((term hq b.bv).add ((term hr b.bu).add
    ((term ht b.bf).add ((term hu b.bl).add ((term hv b.by₀).add (term hw b.bz))))))

theorem cmp_small138 (co : ConstantsIn O) (c : Base138 O σ) (b : Bound138 O σ s)
    {n : ℤ} (nn : n ≠ 0) {p m e : Form65}
    (test : check138 1 2 (cmp138 n p m e) = true)
    (he : Tiny134 O s (e.eval σ)) : Tiny134 O s (p.eval σ - m.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have bz : (σ 9 * σ 13^2) / s ∈ O := by
    have nz := (coef136 co 4).inv (by norm_num)
    have t := O.mul_mem _ _ (as_member nz) b.bz
    convert t using 1
    simp only [varZ138,Form65.eval,Int.cast_ofNat]
    ring
  have e₀ := c.toSide138.sound test
  rw [pow_one] at e₀
  have u : Tiny134 O s ((cmp138 n p m e).eval σ) := by
    have t := e₀.mul bz
    unfold Tiny134 at *
    convert t using 1
    have nz := mul_ne_zero c.ng (pow_ne_zero 2 c.nz)
    rw [div_mul_eq_mul_div,div_right_comm, mul_div_cancel_left₀ _ nz]
  change Tiny134 O s ((n:K)*(p.eval σ+((-1:ℤ):K)*m.eval σ)+((-1:ℤ):K)*e.eval σ) at u
  have t := u.add he
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_one_mul,← sub_eq_add_neg,sub_add_cancel,← sub_eq_add_neg] at t
  exact t.cancel (coef136 co n) (Int.cast_ne_zero.mpr nn)

end QSR.Integration.Ord.AxisField.Lower
