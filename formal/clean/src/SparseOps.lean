import SparseKey

/-! Merge and multiplication for integer-coefficient sparse polynomials.
Input for computation uses strictly increasing positive keys and nonzero
coefficients. The evaluation laws below apply to all lists, including
unsorted ones, repeated keys and zero coefficients. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

/-- Omit an exact cancellation at a shared key. -/
def emit (k : ℕ) (c : ℤ) (p : Poly) : Poly :=
  if c == 0 then p else (k,c) :: p

/-- Scan the right operand while the left head stays fixed. The continuation
evaluates the merge for the strict tail of the left operand. -/
def mergeRow (k : ℕ) (c : ℤ) (p : Poly) (next : Poly → Poly) : Poly → Poly
  | [] => (k,c) :: p
  | (j,d) :: q =>
      if Nat.ble k j then
        if Nat.beq k j then emit k (c+d) (next q)
        else (k,c) :: next ((j,d) :: q)
      else (j,d) :: mergeRow k c p next q

def plus : Poly → Poly → Poly
  | [] => fun q => q
  | (k,c) :: p => mergeRow k c p (plus p)

def timesRow (k : ℕ) (c : ℤ) : Poly → Poly
  | [] => []
  | (j,d) :: q => (k*j,c*d) :: timesRow k c q

def times (k : ℕ) (c : ℤ) (p : Poly) : Poly :=
  if c == 0 then [] else timesRow k c p

def prodRows (q : Poly) : Poly → Poly
  | [] => []
  | (k,c) :: p =>
      match p with
      | [] => times k c q
      | _ :: _ => plus (times k c q) (prodRows q p)

def prod (p : Poly) : Poly → Poly
  | [] => []
  | [(k,c)] => times k c p
  | h :: h' :: q => prodRows (h :: h' :: q) p

variable (e : Env)

theorem ev_emit (k : ℕ) (c : ℤ) (p : Poly) :
    ev e (emit k c p) = (c:ℝ)*e.val k + ev e p := by
  unfold emit
  split
  · next h => simp [beq_iff_eq.mp h]
  · rfl

theorem ev_mergeRow (k : ℕ) (c : ℤ) (p : Poly) (next : Poly → Poly)
    (ih : ∀ q, ev e (next q) = ev e p + ev e q) (q : Poly) :
    ev e (mergeRow k c p next q) = ev e ((k,c) :: p) + ev e q := by
  induction q with
  | nil => simp [mergeRow,ev]
  | cons a q h =>
    rcases a with ⟨j,d⟩
    rw [mergeRow]
    split
    · split
      · next eq =>
        have hj := Nat.eq_of_beq_eq_true eq
        subst j
        rw [ev_emit,ih]
        simp only [ev,Int.cast_add]
        ring
      · rw [ev,ih,ev]
        exact (add_assoc _ _ _).symm
    · simp only [ev,h]
      abel

theorem ev_plus (p q : Poly) : ev e (plus p q) = ev e p + ev e q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    rcases a with ⟨k,c⟩
    exact ev_mergeRow e k c p (plus p) ih q

theorem ev_timesRow (k : ℕ) (c : ℤ) (p : Poly) :
    ev e (timesRow k c p) = ((c:ℝ)*e.val k)*ev e p := by
  induction p with
  | nil => simp [timesRow,ev]
  | cons a p ih =>
    rcases a with ⟨j,d⟩
    rw [timesRow,ev,ih,e.mul,Int.cast_mul,ev]
    ring

theorem ev_times (k : ℕ) (c : ℤ) (p : Poly) :
    ev e (times k c p) = ((c:ℝ)*e.val k)*ev e p := by
  unfold times
  split
  · next h => simp [beq_iff_eq.mp h,ev]
  · exact ev_timesRow e k c p

theorem ev_prodRows (q p : Poly) :
    ev e (prodRows q p) = ev e p * ev e q := by
  induction p with
  | nil => simp [prodRows,ev]
  | cons a p ih =>
    rcases a with ⟨k,c⟩
    cases p with
    | nil => simp [prodRows,ev_times,ev]
    | cons b p =>
      change ev e (plus (times k c q) (prodRows q (b :: p))) = _
      rw [ev_plus,ev_times,ih]
      simp only [ev,add_mul]

theorem ev_prod (p q : Poly) : ev e (prod p q) = ev e p * ev e q := by
  cases q with
  | nil => simp [prod,ev]
  | cons a q =>
    rcases a with ⟨k,c⟩
    cases q with
    | nil => simp [prod,ev_times,ev,mul_comm]
    | cons b q => exact ev_prodRows e _ p

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
