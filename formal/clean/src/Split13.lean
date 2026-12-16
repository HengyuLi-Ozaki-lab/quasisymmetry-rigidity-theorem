import SparseCheck

/-! Partition on v² before merging. A long tail of higher keys is then
visited a bounded number of times, independently of the number of reductions. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

def rest : Poly → Poly
  | [] => []
  | (k,a)::p => if Nat.beq (k%4) 0 then rest p else (k,a)::rest p

def quot4 : Poly → Poly
  | [] => []
  | (k,a)::p => if Nat.beq (k%4) 0 then (k/4,a)::quot4 p else quot4 p

def merge4 (p : Poly) :=
  let q := quot4 p
  plus (rest p) (plus (times 21 1 q) (plus (times 9 (-1) q) (times 25 (-1) q)))

theorem ev_split4 (e : Env) (p : Poly) :
    ev e p = ev e (rest p) + e.val 4 * ev e (quot4 p) := by
  induction p with
  | nil => simp [rest,quot4,ev]
  | cons a p ih =>
    obtain ⟨k,a⟩ := a
    rw [rest,quot4,ev]
    split
    · next h =>
      have d := Nat.eq_of_beq_eq_true h
      have eq : e.val k = e.val 4 * e.val (k / 4) :=
        (congrArg e.val (show k = 4 * (k / 4) by omega)).trans (e.mul _ _)
      rw [ev,eq,ih]
      ring
    · rw [ev,ih]
      ring

def reduce4 : ℕ → Poly → Poly
  | 0,p => p
  | n+1,p => merge4 (reduce4 n p)

theorem eval_reduce4 (e : Env) (h : e.val 4 = e.val 21 - e.val 9 - e.val 25)
    (n : ℕ) (p : Poly) : ev e (reduce4 n p) = ev e p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    rw [reduce4,ev_split4 e (reduce4 n p),h]
    simp only [merge4,ev_plus,ev_times,Int.cast_neg,Int.cast_one]
    ring

theorem sound4 {e : Env} {x y : ℝ} {a b : Frac}
    (h : e.val 4 = e.val 21 - e.val 9 - e.val 25)
    (p : Good e x a) (q : Good e y b) (n : ℕ)
    (test : reduce4 n (sub a b).num = []) : x = y := by
  have r := p.sub q
  have z := r.2
  rw [← eval_reduce4 e h n,test,ev] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right r.1)

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
