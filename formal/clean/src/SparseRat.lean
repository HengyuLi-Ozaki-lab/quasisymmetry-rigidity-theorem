import SparseOps

/-! Rational arithmetic with single-monomial denominators. Validity of
denominators is carried by the proof of representation. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

structure Mon where
  key : ℕ
  coeff : ℕ

def unit : Mon := ⟨1,1⟩
def combine (a b : Mon) : Mon := ⟨a.key*b.key,a.coeff*b.coeff⟩
def raise (a : Mon) (n : ℕ) : Mon := ⟨a.key^n,a.coeff^n⟩
noncomputable def weight (e : Env) (a : Mon) : ℝ := (a.coeff:ℝ)*e.val a.key

structure Frac where
  num : Poly
  den : Mon

def bump (a : Mon) (p : Poly) : Poly :=
  if Nat.beq a.key 1 && Nat.beq a.coeff 1 then p else times a.key (.ofNat a.coeff) p

def bumpSign (a : Mon) (p : Poly) : Poly := times a.key (-Int.ofNat a.coeff) p
def pos (n : ℕ) : Frac := ⟨if n == 0 then [] else [(1,Int.ofNat n)],unit⟩
def atom (n : ℕ) : Frac := ⟨[(n,1)],unit⟩
def add (a b : Frac) : Frac :=
  if Nat.beq a.den.key b.den.key && Nat.beq a.den.coeff b.den.coeff then
    ⟨plus a.num b.num,a.den⟩
  else ⟨plus (bump b.den a.num) (bump a.den b.num),combine a.den b.den⟩
def sub (a b : Frac) : Frac :=
  if Nat.beq a.den.key b.den.key && Nat.beq a.den.coeff b.den.coeff then
    ⟨plus a.num (times 1 (-1) b.num),a.den⟩
  else ⟨plus (bump b.den a.num) (bumpSign a.den b.num),combine a.den b.den⟩
def mul (a b : Frac) : Frac := ⟨prod a.num b.num,combine a.den b.den⟩
def neg (a : Frac) : Frac := ⟨times 1 (-1) a.num,a.den⟩
def divide (a : Frac) (b : Mon) : Frac := ⟨a.num,combine a.den b⟩
def powers (p : Poly) : ℕ → Poly
  | 0 => [(1,1)]
  | n+1 => prod p (powers p n)
def power (a : Frac) (n : ℕ) : Frac := ⟨powers a.num n,raise a.den n⟩

def Good (e : Env) (x : ℝ) (a : Frac) : Prop :=
  weight e a.den ≠ 0 ∧ ev e a.num = x * weight e a.den

variable (e : Env)

theorem weight_combine (a b : Mon) :
    weight e (combine a b) = weight e a * weight e b := by
  simp only [weight,combine,Nat.cast_mul,e.mul]
  ring

theorem weight_raise (a : Mon) (n : ℕ) :
    weight e (raise a n) = weight e a ^ n := by
  have h : e.val (a.key ^ n) = e.val a.key ^ n := by
    induction n with
    | zero => simp [e.one]
    | succ n ih => rw [pow_succ,pow_succ,e.mul,ih]
  simp only [weight,raise,Nat.cast_pow,h,mul_pow]

theorem ev_bump (a : Mon) (p : Poly) : ev e (bump a p) = weight e a * ev e p := by
  unfold bump
  split
  · next h =>
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    simp [weight,h,e.one]
  · simp [weight,ev_times]

theorem ev_powers (p : Poly) (n : ℕ) : ev e (powers p n) = ev e p ^ n := by
  induction n with
  | zero => simp [powers,ev,e.one]
  | succ n ih => rw [powers,ev_prod,ih,pow_succ']

theorem good_pos (n : ℕ) : Good e (n:ℝ) (pos n) := by
  by_cases h : n = 0 <;> simp [Good,pos,weight,unit,ev,e.one,h]

theorem good_atom (n : ℕ) : Good e (e.val n) (atom n) := by
  simp [Good,atom,weight,unit,ev,e.one]

variable {e} {a b : Frac} {x y : ℝ}

private theorem weights_equal (h :
    (Nat.beq a.den.key b.den.key && Nat.beq a.den.coeff b.den.coeff) = true) :
    weight e a.den = weight e b.den := by
  simp only [Bool.and_eq_true,Nat.beq_eq] at h
  simp [weight,h]

theorem Good.add (p : Good e x a) (q : Good e y b) : Good e (x+y) (add a b) := by
  unfold Sparse.add
  split
  · next h =>
    exact ⟨p.1,by simp only [ev_plus,p.2,q.2,weights_equal h,add_mul]⟩
  · simp only [Good,weight_combine,ev_plus,ev_bump,p.2,q.2]
    exact ⟨mul_ne_zero p.1 q.1,by ring⟩

theorem Good.sub (p : Good e x a) (q : Good e y b) : Good e (x-y) (sub a b) := by
  unfold Sparse.sub
  split
  · next h =>
    refine ⟨p.1,?_⟩
    simp only [ev_plus,ev_times,e.one,p.2,q.2,weights_equal h,Int.cast_neg,Int.cast_one]
    ring
  · have step : ev e (bumpSign a.den b.num) = -weight e a.den * ev e b.num := by
      simp [bumpSign,ev_times,weight]
    simp only [Good,weight_combine,ev_plus,ev_bump,step,p.2,q.2]
    exact ⟨mul_ne_zero p.1 q.1,by ring⟩

theorem Good.mul (p : Good e x a) (q : Good e y b) : Good e (x*y) (mul a b) := by
  simp only [Good,Sparse.mul,ev_prod,p.2,q.2,weight_combine]
  exact ⟨mul_ne_zero p.1 q.1,by ring⟩

theorem Good.neg (p : Good e x a) : Good e (-x) (neg a) := by
  refine ⟨p.1,?_⟩
  simp [Sparse.neg,ev_times,p.2,e.one]

theorem Good.pow (p : Good e x a) (n : ℕ) : Good e (x^n) (power a n) := by
  simp only [Good,power,ev_powers,weight_raise,p.2,mul_pow]
  exact ⟨pow_ne_zero _ p.1,trivial⟩

theorem Good.div (p : Good e x a) (d : Mon) (hy : weight e d = y) (nz : y ≠ 0) :
    Good e (x/y) (divide a d) := by
  simp only [Good,divide,weight_combine,hy,p.2]
  exact ⟨mul_ne_zero p.1 nz,by rw [mul_comm (weight e a.den),← mul_assoc,div_mul_cancel₀ _ nz]⟩

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
