import FourData

namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

structure Env where
  val : ℕ → ℝ
  one : val 1 = 1
  mul : ∀ a b, val (a*b) = val a * val b

abbrev Poly := List (ℕ × ℤ)

noncomputable def ev (e : Env) : Poly → ℝ
  | [] => 0
  | (k,c) :: q => (c:ℝ) * e.val k + ev e q

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
