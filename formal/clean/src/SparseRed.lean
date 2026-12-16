import SparseOps
import SparseEnv

/-! One application of the conic relation per original monomial containing
a factor v². Newly emitted terms are merged, not reduced a second time.
On positive sorted keys the smallest replacement key exceeds the original
key, so a term without v² can be kept directly at the front. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

def red : Poly → Poly
  | [] => []
  | (k,a) :: q =>
    if Nat.beq (k % 4) 0 then
      let n := k / 4
      plus [(9*n,-a),(21*n,a),(25*n,-a)] (red q)
    else (k,a) :: red q

theorem ev_red (e : Env) (h : e.val 4 = e.val 21 - e.val 9 - e.val 25)
    (p : Poly) : ev e (red p) = ev e p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨k,a⟩ := a
    rw [red]
    split
    · next hd =>
      have d := Nat.eq_of_beq_eq_true hd
      have key : e.val k = e.val 4 * e.val (k / 4) :=
        (congrArg e.val (show k = 4 * (k / 4) by omega)).trans (e.mul _ _)
      rw [ev_plus,ih]
      simp only [ev,e.mul,key,h,Int.cast_neg]
      ring
    · rw [ev,ih,ev]

theorem conic (c M t u v : ℝ) (z : High) (h : v^2 = M*u-u^2-c^2) :
    let e := «variables» c M t u v z
    e.val 4 = e.val 21 - e.val 9 - e.val 25 := by
  let e := «variables» c M t u v z
  have h4 : e.val 4 = e.val 2 * e.val 2 := e.mul 2 2
  have h9 : e.val 9 = e.val 3 * e.val 3 := e.mul 3 3
  have h21 : e.val 21 = e.val 7 * e.val 3 := e.mul 7 3
  have h25 : e.val 25 = e.val 5 * e.val 5 := e.mul 5 5
  change e.val 4 = e.val 21 - e.val 9 - e.val 25
  rw [h4,h21,h9,h25]
  simpa only [e,v2,v3,v5,v7,← sq] using h

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
