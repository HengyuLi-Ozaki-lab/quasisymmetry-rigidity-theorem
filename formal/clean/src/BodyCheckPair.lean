import BodyCheckPair0
import BodyCheckPair1
import BodyCheckPair2
import BodyCheckPair3

/-! Direct coefficient checks of the cubic longitudinal equation.
Each slot uses the full convolution from the recipe. The substitution for
M is valid on both halves of the conic, including y=0. Neither the cubic
density nor the common quartic coefficient is specified. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

theorem verify_pair (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (a : Data3 p q w) (j : ℕ) (hj : j ≤ 3) :
    pair3 p w l (trialF p.c p.M p.t q (p.x^2) p.y)
      (trialD p.c p.M p.t q (p.x^2) p.y) j = 0 := by
  interval_cases j
  · exact pair_test0 p q w l a
  · exact pair_test1 p q w l a
  · exact pair_test2 p q w l a
  · exact pair_test3 p q w l a

end QSR.Integration.Ord.Lead.Perm.Body
