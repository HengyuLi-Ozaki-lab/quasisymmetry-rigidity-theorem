import Align13

/-! Avoid making one merge for each entry of a long polynomial
when the other factor has only two or three terms. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

def longer : Poly → Poly → Bool
  | [],_ => false
  | _::_,[] => true
  | _::a,_::b => longer a b

def shortProd (a b : Frac) :=
  if longer a.num b.num then mul b a else mul a b

theorem Good.shortProd {e : Env} {a b : Frac} {x y : ℝ}
    (p : Good e x a) (q : Good e y b) :
    Good e (x*y) (Sparse.shortProd a b) := by
  unfold Sparse.shortProd
  split
  · rw [mul_comm]
    exact q.mul p
  · exact p.mul q

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
