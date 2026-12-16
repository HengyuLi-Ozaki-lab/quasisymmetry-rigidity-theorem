import SparseRat
import SparseRed

/-! Proof combinators for a polynomial equality. Only the zero check below
needs computation. It is an equality of closed lists in the Lean kernel. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

variable {e : Env} {x y : ℝ} {a b : Frac}

theorem named (e : Env) (i : ℕ) (x : ℝ) (eq : e.val i = x) : Good e x (atom i) :=
  eq ▸ good_atom e i

theorem zero (e : Env) : Good e 0 (pos 0) := by simpa using good_pos e 0
theorem one (e : Env) : Good e 1 (pos 1) := by simpa using good_pos e 1

def Rep (e : Env) (x : ℝ) (d : Mon) := weight e d = x ∧ x ≠ 0

theorem rep1 (e : Env) : Rep e 1 unit := by simp [Rep,weight,unit,e.one]
theorem repNat (e : Env) (n : ℕ) : Rep e (↑(n+1:ℕ)) ⟨1,n+1⟩ := by
  simp [Rep,weight,e.one]
  positivity
theorem repVar (e : Env) (i : ℕ) (x : ℝ) (eq : e.val i = x) (hx : x ≠ 0) :
    Rep e x ⟨i,1⟩ := ⟨by simp [weight,eq],hx⟩
variable {d f : Mon}

theorem repMul (p : Rep e x d) (q : Rep e y f) : Rep e (x*y) (combine d f) :=
  ⟨by rw [weight_combine,p.1,q.1],mul_ne_zero p.2 q.2⟩
theorem repPow (p : Rep e x d) (n : ℕ) : Rep e (x^n) (raise d n) :=
  ⟨by rw [weight_raise,p.1],pow_ne_zero _ p.2⟩
theorem repDiv (p : Good e x a) (q : Rep e y d) : Good e (x/y) (divide a d) :=
  p.div d q.1 q.2
theorem repInv (q : Rep e y d) : Good e y⁻¹ (divide (pos 1) d) := by
  simpa only [one_div] using repDiv (one e) q

def clean : ℕ → Poly → Poly
  | 0,p => p
  | n+1,p => red (clean n p)

theorem ev_clean (e : Env) (h : e.val 4 = e.val 21 - e.val 9 - e.val 25)
    (n : ℕ) (p : Poly) : ev e (clean n p) = ev e p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [clean,ev_red e h,ih]

theorem sound (h : e.val 4 = e.val 21 - e.val 9 - e.val 25)
    (p : Good e x a) (q : Good e y b) (n : ℕ)
    (test : clean n (sub a b).num = []) : x = y := by
  have r := p.sub q
  have z := r.2
  rw [← ev_clean e h n,test,ev] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right r.1)

theorem positiveM (p : AtPoint) : p.M ≠ 0 := by
  have hx := p.hx
  have hc := p.hc
  have c := p.conic
  intro h
  rw [h,zero_mul] at c
  nlinarith [sq_pos_of_pos hc,sq_nonneg (p.x^2),sq_nonneg p.y]

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
