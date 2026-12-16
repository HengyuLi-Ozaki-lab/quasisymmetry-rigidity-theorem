import Witness166
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAT
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}


inductive Expr where
  | atom (i : ℕ)
  | lit (n : ℕ)
  | add (x y : Expr)
  | mul (x y : Expr)
  | neg (x : Expr)
  | pow (x : Expr) (n : ℕ)

noncomputable def Expr.eval {F : Type} [CommRing F] (v : ℕ → F) : Expr → F :=
  @Expr.rec (fun _ => F) v (fun n => (n : F)) (fun _ _ p q => p+q)
    (fun _ _ p q => p*q) (fun _ p => -p) (fun _ n p => p^n)

theorem Expr.red {v : ℕ → K} {r : ℕ → ResidueField O}
    (h : ∀ j, Reduces O (v j) (r j)) (e : Expr) :
    Reduces O (e.eval v) (e.eval r) := by
  induction e with
  | atom i => exact h i
  | lit n => exact CubicI.num O n
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | pow _ n a => exact a.pow n

noncomputable def degree (i : ℕ) :=
  if i=4 then 1 else
  if i=9 then 1 else
  if i=10 then 2 else
  if i=11 then 3 else
  if i=12 then 4 else
  if i=13 then 1 else
  if i=14 then 2 else
  if i=15 then 3 else
  if i=16 then 4 else
  0

noncomputable def Expr.wt : Expr → ℕ :=
  @Expr.rec (fun _ => ℕ) degree (fun _ => 0) (fun _ _ a _ => a)
    (fun _ _ a b => a+b) (fun _ n => n) (fun _ n d => d*n)

noncomputable def Expr.ok : Expr → Bool :=
  @Expr.rec (fun _ => Bool) (fun _ => true) (fun _ => true)
    (fun x y u v => u && v && decide (x.wt=y.wt))
    (fun _ _ u v => u && v) (fun _ u => u) (fun _ _ u => u)

theorem Expr.hom {v w : ℕ → K} (e : K) (h : ∀ i, e^degree i * v i = w i)
    (x : Expr) (a : x.ok = true) : e^x.wt * x.eval v = x.eval w := by
  induction x with
  | atom i => exact h i
  | lit n => change e^0*(n:K)=(n:K);rw [pow_zero,one_mul]
  | add x y u b =>
    change (x.ok && y.ok && decide (x.wt=y.wt)) = true at a
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    change e^x.wt * (x.eval v + y.eval v) = x.eval w + y.eval w
    rw [mul_add,u a.1.1,a.2,b a.1.2]
  | mul x y u b =>
    change (x.ok && y.ok) = true at a
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
    change e^(x.wt+y.wt) * (x.eval v * y.eval v) = x.eval w * y.eval w
    rw [pow_add,mul_mul_mul_comm,u p,b q]
  | neg x u =>
    change e^x.wt * -x.eval v = -x.eval w
    rw [mul_neg,u a]
  | pow x n u =>
    change e^(x.wt*n) * (x.eval v)^n = (x.eval w)^n
    rw [pow_mul,←mul_pow,u a]

noncomputable def moving {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 r9 r10 r11 r12 r13 r14 r15 r16 : F) (idx : ℕ) : F :=
  if idx=0 then a else
  if idx=1 then b else
  if idx=2 then lam else
  if idx=3 then w else
  if idx=4 then t else
  if idx=5 then r5 else
  if idx=6 then r6 else
  if idx=7 then r7 else
  if idx=8 then r8 else
  if idx=9 then p else
  if idx=10 then f else
  if idx=11 then j else
  if idx=12 then s else
  if idx=13 then z else
  if idx=14 then z1 else
  if idx=15 then z2 else
  if idx=16 then z3 else
  if idx=17 then w1 else
  if idx=18 then w2 else
  if idx=19 then w3 else
  if idx=20 then r9 else
  if idx=21 then r10 else
  if idx=22 then r11 else
  if idx=23 then r12 else
  if idx=24 then r13 else
  if idx=25 then r14 else
  if idx=26 then r15 else
  if idx=27 then r16 else
  0

noncomputable def scaling {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 : F) (idx : ℕ) : F :=
  if idx=0 then a else
  if idx=1 then b else
  if idx=2 then lam else
  if idx=3 then w else
  if idx=4 then t else
  if idx=5 then r5 else
  if idx=6 then r6 else
  if idx=7 then r7 else
  if idx=8 then r8 else
  if idx=9 then x else
  if idx=10 then p else
  if idx=11 then f else
  if idx=12 then j else
  if idx=13 then y else
  if idx=14 then v else
  if idx=15 then g else
  if idx=16 then i else
  if idx=17 then r9 else
  if idx=18 then r10 else
  if idx=19 then r11 else
  if idx=20 then r12 else
  if idx=21 then r13 else
  if idx=22 then r14 else
  if idx=23 then r15 else
  if idx=24 then r16 else
  0

theorem moving_zero {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 r9 r10 r11 r12 r13 r14 r15 r16 : F)
    (idx : ℕ) (hi : 28 ≤ idx) : moving a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 r9 r10 r11 r12 r13 r14 r15 r16 idx = 0 := by
  unfold moving
  have ne (j : ℕ) (hj : j<28) : idx≠j := by omega
  rw [if_neg (ne 0 (by decide)),if_neg (ne 1 (by decide)),if_neg (ne 2 (by decide)),if_neg (ne 3 (by decide)),if_neg (ne 4 (by decide)),if_neg (ne 5 (by decide)),if_neg (ne 6 (by decide)),if_neg (ne 7 (by decide)),if_neg (ne 8 (by decide)),if_neg (ne 9 (by decide)),if_neg (ne 10 (by decide)),if_neg (ne 11 (by decide)),if_neg (ne 12 (by decide)),if_neg (ne 13 (by decide)),if_neg (ne 14 (by decide)),if_neg (ne 15 (by decide)),if_neg (ne 16 (by decide)),if_neg (ne 17 (by decide)),if_neg (ne 18 (by decide)),if_neg (ne 19 (by decide)),if_neg (ne 20 (by decide)),if_neg (ne 21 (by decide)),if_neg (ne 22 (by decide)),if_neg (ne 23 (by decide)),if_neg (ne 24 (by decide)),if_neg (ne 25 (by decide)),if_neg (ne 26 (by decide)),if_neg (ne 27 (by decide))]

theorem scaling_zero {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 : F)
    (idx : ℕ) (hi : 25 ≤ idx) : scaling a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 idx = 0 := by
  unfold scaling
  have ne (j : ℕ) (hj : j<25) : idx≠j := by omega
  rw [if_neg (ne 0 (by decide)),if_neg (ne 1 (by decide)),if_neg (ne 2 (by decide)),if_neg (ne 3 (by decide)),if_neg (ne 4 (by decide)),if_neg (ne 5 (by decide)),if_neg (ne 6 (by decide)),if_neg (ne 7 (by decide)),if_neg (ne 8 (by decide)),if_neg (ne 9 (by decide)),if_neg (ne 10 (by decide)),if_neg (ne 11 (by decide)),if_neg (ne 12 (by decide)),if_neg (ne 13 (by decide)),if_neg (ne 14 (by decide)),if_neg (ne 15 (by decide)),if_neg (ne 16 (by decide)),if_neg (ne 17 (by decide)),if_neg (ne 18 (by decide)),if_neg (ne 19 (by decide)),if_neg (ne 20 (by decide)),if_neg (ne 21 (by decide)),if_neg (ne 22 (by decide)),if_neg (ne 23 (by decide)),if_neg (ne 24 (by decide))]

theorem scaling_eq (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 e : K) (idx : ℕ) :
    e^degree idx * scaling a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 idx = scaling a b lam w (e*t) r5 r6 r7 r8 (e^1*x) (e^2*p) (e^3*f) (e^4*j) (e^1*y) (e^2*v) (e^3*g) (e^4*i) r9 r10 r11 r12 r13 r14 r15 r16 idx := by
  by_cases top : 25 ≤ idx
  · rw [scaling_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx top,scaling_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx top,mul_zero]
  · have h : idx < 25 := Nat.lt_of_not_ge top
    interval_cases idx
    · change e^0*a=a;rw [pow_zero,one_mul]
    · change e^0*b=b;rw [pow_zero,one_mul]
    · change e^0*lam=lam;rw [pow_zero,one_mul]
    · change e^0*w=w;rw [pow_zero,one_mul]
    · exact congrArg (fun a : K => a*t) (pow_one e)
    · change e^0*r5=r5;rw [pow_zero,one_mul]
    · change e^0*r6=r6;rw [pow_zero,one_mul]
    · change e^0*r7=r7;rw [pow_zero,one_mul]
    · change e^0*r8=r8;rw [pow_zero,one_mul]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change e^0*r9=r9;rw [pow_zero,one_mul]
    · change e^0*r10=r10;rw [pow_zero,one_mul]
    · change e^0*r11=r11;rw [pow_zero,one_mul]
    · change e^0*r12=r12;rw [pow_zero,one_mul]
    · change e^0*r13=r13;rw [pow_zero,one_mul]
    · change e^0*r14=r14;rw [pow_zero,one_mul]
    · change e^0*r15=r15;rw [pow_zero,one_mul]
    · change e^0*r16=r16;rw [pow_zero,one_mul]

theorem moving_eq {a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 r9 r10 r11 r12 r13 r14 r15 r16 : K} {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ f₀ j₀ s₀ z₀ z1₀ z2₀ z3₀ w1₀ w2₀ w3₀ r9₀ r10₀ r11₀ r12₀ r13₀ r14₀ r15₀ r16₀ : ResidueField O}
    (ra : Reduces O a a₀)
    (rb : Reduces O b b₀)
    (rlam : Reduces O lam lam₀)
    (rw : Reduces O w w₀)
    (rt : Reduces O t t₀)
    (rr5 : Reduces O r5 r5₀)
    (rr6 : Reduces O r6 r6₀)
    (rr7 : Reduces O r7 r7₀)
    (rr8 : Reduces O r8 r8₀)
    (rp : Reduces O p p₀)
    (rf : Reduces O f f₀)
    (rj : Reduces O j j₀)
    (rs : Reduces O s s₀)
    (rz : Reduces O z z₀)
    (rz1 : Reduces O z1 z1₀)
    (rz2 : Reduces O z2 z2₀)
    (rz3 : Reduces O z3 z3₀)
    (rw1 : Reduces O w1 w1₀)
    (rw2 : Reduces O w2 w2₀)
    (rw3 : Reduces O w3 w3₀)
    (rr9 : Reduces O r9 r9₀)
    (rr10 : Reduces O r10 r10₀)
    (rr11 : Reduces O r11 r11₀)
    (rr12 : Reduces O r12 r12₀)
    (rr13 : Reduces O r13 r13₀)
    (rr14 : Reduces O r14 r14₀)
    (rr15 : Reduces O r15 r15₀)
    (rr16 : Reduces O r16 r16₀)
    (idx : ℕ) :
    Reduces O (moving a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 r9 r10 r11 r12 r13 r14 r15 r16 idx) (moving a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ f₀ j₀ s₀ z₀ z1₀ z2₀ z3₀ w1₀ w2₀ w3₀ r9₀ r10₀ r11₀ r12₀ r13₀ r14₀ r15₀ r16₀ idx) := by
  by_cases a' : 28 ≤ idx
  · rw [moving_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx a',moving_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx a']
    exact Reduces.zero O
  · have h' : idx < 28 := Nat.lt_of_not_ge a'
    interval_cases idx
    · exact ra
    · exact rb
    · exact rlam
    · exact rw
    · exact rt
    · exact rr5
    · exact rr6
    · exact rr7
    · exact rr8
    · exact rp
    · exact rf
    · exact rj
    · exact rs
    · exact rz
    · exact rz1
    · exact rz2
    · exact rz3
    · exact rw1
    · exact rw2
    · exact rw3
    · exact rr9
    · exact rr10
    · exact rr11
    · exact rr12
    · exact rr13
    · exact rr14
    · exact rr15
    · exact rr16

end QSR.Integration.Ord.AxisField.Lower.FourthAT
