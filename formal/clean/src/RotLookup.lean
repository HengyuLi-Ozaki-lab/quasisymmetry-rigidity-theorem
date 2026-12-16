import FifthTest
import FifthExtract

/-! Expand the magnetic division only once in degree five, using the
previously verified chart below that degree. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged

theorem lookup5 (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ)
    (n j : ℕ) (hn : n ≤ 5) (hj : j ≤ 5) :
    mag5 p z e g n j =
      if n = 5 then fluxVec p z e g 5 j -
        cost (setup p z e g) (Four.magnetic p z (locF p z) (locV p z)) 5 j
      else Four.magnetic p z (locF p z) (locV p z) n j := by
  split
  · next he => subst n; exact mag5_top p z e g j hj
  · exact mag5_low p z e g n (by omega) j

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
