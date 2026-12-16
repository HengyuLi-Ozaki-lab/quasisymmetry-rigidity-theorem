import BodyRecipe
import BodyDivision

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

def curl3 (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F D : Jets) (j : ℕ) :=
  curl p F (field3 w (num p w l F (flow3 p F D))) j - curlTarget w 2 j

end QSR.Integration.Ord.Lead.Perm.Body
