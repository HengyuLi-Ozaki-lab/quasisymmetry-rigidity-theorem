import TesterBE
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

theorem cap_weighted (v : Bool) (h : p.cap a) : (weighted v p).cap a := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap a (if dark 0 i=v then Raw.node i u (weighted v p) else weighted v p)
    split
    · exact ⟨h.1,ih h.2⟩
    · exact ih h.2

theorem partition (σ : ℕ → K) (p : Raw) :
    p.meaning σ=(weighted true p).meaning σ+(weighted false p).meaning σ := by
  induction p with
  | nil => change (0:K)=0+0;ring
  | node i u p ih =>
    change (Raw.node i u p).meaning σ=
      (if dark 0 i=true then Raw.node i u (weighted true p) else weighted true p).meaning σ+
      (if dark 0 i=false then Raw.node i u (weighted false p) else weighted false p).meaning σ
    cases h : dark 0 i <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,Raw.mn,ih] <;> ring

theorem Bound.pure (c : Bound O σ ρ R S) (n : ℕ) (p : Raw) :
    (shell n (weighted true p)).meaning σ/(ρ^n*(R^2*S))∈O := by
  induction p with
  | nil => change (0:K)/_∈O;rw [zero_div];exact O.zero_mem
  | node i u p ih =>
    change (shell n (if dark 0 i=true then Raw.node i u (weighted true p) else weighted true p)).meaning σ/_∈O
    split
    · next h =>
      change Raw.meaning σ (if cost i=n then Raw.node i u (shell n (weighted true p))
          else shell n (weighted true p))/_∈O
      split
      · next e =>
        rw [Raw.mn,add_div,mul_div_assoc]
        exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem O.toSubring u)
          (by rw [←e];exact c.light h)) ih
      · exact ih
    · exact ih

theorem Bound.erase (c : Bound O σ ρ R S) (n k : ℕ) (p : Raw) :
    Tiny134 O ((σ 9)^k*(ρ^n*(R^2*S))) (p.meaning σ-(leave n k p).meaning σ) := by
  induction p with
  | nil => change Tiny134 O _ (0-0);rw [sub_zero];exact Tiny134.zero140 _ _
  | node i u p ih =>
    change Tiny134 O _ ((Raw.node i u p).meaning σ -
      (if n+2*k<cost i ∧ dark k i=true then leave n k p else Raw.node i u (leave n k p)).meaning σ)
    split
    · next h =>
      rw [Raw.mn,add_sub_assoc]
      exact ((c.heavy h.2 h.1).num u).add ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub];exact ih

theorem Bound.eraseEmpty (c : Bound O σ ρ R S)
    (h : Pack.empty (imag131 (leave n k p))=true) :
    Tiny134 O ((σ 9)^k*(ρ^n*(R^2*S))) (p.meaning σ) := by
  have z : imag131 (leave n k p)=.nil := by
    cases e : imag131 (leave n k p) with
    | nil => rfl
    | node => rw [e] at h;exact False.elim (Bool.false_ne_true h)
  have t := c.erase n k p
  rw [←imag_spec131 c.at₀.sq (leave n k p),z] at t
  change Tiny134 O _ (p.meaning σ-0) at t
  rwa [sub_zero] at t

theorem Bound.over (c : Bound O σ ρ R S) (n : ℕ) (p : Raw) :
    Tiny134 O (ρ^n*(R^2*S)) ((weighted true p).meaning σ-(head n (weighted true p)).meaning σ) := by
  induction p with
  | nil => change Tiny134 O _ (0-0);rw [sub_zero];exact Tiny134.zero140 _ _
  | node i u p ih =>
    change Tiny134 O _ ((if dark 0 i=true then Raw.node i u (weighted true p) else weighted true p).meaning σ-
      (head n (if dark 0 i=true then Raw.node i u (weighted true p) else weighted true p)).meaning σ)
    split
    · next h =>
      change Tiny134 O _ ((Raw.node i u (weighted true p)).meaning σ -
        (if cost i≤n then Raw.node i u (head n (weighted true p)) else head n (weighted true p)).meaning σ)
      split
      · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub];exact ih
      · next e =>
        have z := c.heavy (n:=n) h (by omega)
        rw [pow_zero,one_mul] at z
        rw [Raw.mn,add_sub_assoc]
        exact (z.num u).add ih
    · exact ih

theorem Bound.layer (c : Bound O σ ρ R S) (hp : p.cap a) (hq : q.cap b) (s : a+b<65536)
    (le : j ≤ n) :
    Tiny134 O (ρ^n*(R^2*S)) ((shell j (weighted true p)).meaning σ*q.meaning σ-
      (CutBB.layer n (weighted true p) q j).meaning σ) ∧
      (CutBB.layer n (weighted true p) q j).cap (a+b) := by
  obtain ⟨eq,h⟩ := Raw.fast_spec σ (cap_shell j (cap_weighted _ hp)) (cap_head (n-j) hq) s
  refine ⟨?_,h⟩
  rw [CutBB.layer,eq,←mul_sub]
  have t := (c.at₀.upper (n-j) q).mul (c.pure j p)
  unfold Tiny134 at t
  rw [div_mul_eq_mul_div,div_div,mul_right_comm,←pow_add,Nat.add_sub_of_le le] at t
  exact t

theorem Bound.telescoped (c : Bound O σ ρ R S) (hp : p.cap a) (hq : q.cap b) (s : a+b<65536)
    (le : j ≤ n) :
    Tiny134 O (ρ^n*(R^2*S)) ((head j (weighted true p)).meaning σ*q.meaning σ-
      (telescope n (weighted true p) q j).meaning σ) ∧
      (telescope n (weighted true p) q j).cap (a+b) := by
  induction j with
  | zero =>
    rw [CutBB.head_zero]
    exact c.layer hp hq s le
  | succ j ih =>
    obtain ⟨t,e⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨u,f⟩ := c.layer hp hq s le
    refine ⟨?_,Raw.plus_cap e f⟩
    change Tiny134 O _ ((head (j+1) (weighted true p)).meaning σ*q.meaning σ-
      ((telescope n (weighted true p) q j).plus (CutBB.layer n (weighted true p) q (j+1))).meaning σ)
    rw [head_succ,Raw.plus_spec,add_mul,add_sub_add_comm]
    exact t.add u

theorem Bound.short (c : Bound O σ ρ R S) (n : ℕ)
    (hp : p.cap a) (hq : q.cap b) (s : a+b<65536) :
    Tiny134 O (ρ^n*(R^2*S)) ((weighted true p).meaning σ*q.meaning σ-
      (product n (weighted true p) q).meaning σ) ∧
      (product n (weighted true p) q).cap (a+b) := by
  obtain ⟨t,e⟩ := c.telescoped hp hq s (le_refl n)
  have i := c.at₀.equal 0 q
  rw [pow_zero,div_one,←CutBB.head_zero] at i
  have j := c.at₀.upper 0 q
  unfold Tiny134 at j
  rw [pow_zero,div_one] at j
  have q0 := O.toSubring.add_mem (as_member j) i
  rw [sub_add_cancel] at q0
  have v := (c.over n p).mul q0
  rw [mul_comm (q.meaning σ),sub_mul] at v
  have w := v.add t
  rw [sub_add_sub_cancel] at w
  exact ⟨w,e⟩

theorem Bound.window (c : Bound O σ ρ R S) (n : ℕ)
    (hp : p.cap a) (hq : q.cap b) (s : a+b<65536) :
    Tiny134 O (ρ^n*(R^2*S)) (p.meaning σ*q.meaning σ-(mix n p q).meaning σ) ∧
      (mix n p q).cap (a+b) := by
  obtain ⟨r,m⟩ := c.short n hp hq s
  obtain ⟨t,l⟩ := c.short n hq (cap_weighted false hp) (by omega)
  rw [Nat.add_comm b a] at l
  obtain ⟨v,u⟩ := Raw.fast_spec σ (cap_weighted false hp) (cap_weighted false hq) s
  refine ⟨?_,Raw.plus_cap m (Raw.plus_cap l u)⟩
  rw [mix,Raw.plus_spec,Raw.plus_spec,v]
  convert r.add t using 1
  linear_combination q.meaning σ * (partition σ p) +
    (weighted false p).meaning σ * (partition σ q)

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
