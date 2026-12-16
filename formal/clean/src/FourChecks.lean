import FourObligation
import FourRad0
import FourRad1
import FourRad2
import FourRad3
import FourRad4
import FourLon0
import FourLon1
import FourLon2
import FourLon3
import FourLon4
import FourVol0
import FourVol1
import FourVol2
import FourVol3
import FourRot0
import FourRot1
import FourRot2
import FourRot3

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged QSR.Target QSR.LocalJet

theorem allRad (p : AtPoint) (z : High) (j : ℕ) (hj : j ≤ 4) :
    rad p z j = 0 := by
  interval_cases j
  · exact checkRad0 p z
  · exact checkRad1 p z
  · exact checkRad2 p z
  · exact checkRad3 p z
  · exact checkRad4 p z

theorem allLon (p : AtPoint) (z : High) (j : ℕ) (hj : j ≤ 4) :
    lon p z j = 0 := by
  interval_cases j
  · exact checkLon0 p z
  · exact checkLon1 p z
  · exact checkLon2 p z
  · exact checkLon3 p z
  · exact checkLon4 p z

theorem allVol (p : AtPoint) (z : High) (j : ℕ) (hj : j ≤ 3) :
    vol p z j = 0 := by
  interval_cases j
  · exact checkVol0 p z
  · exact checkVol1 p z
  · exact checkVol2 p z
  · exact checkVol3 p z

theorem allRot (p : AtPoint) (z : High) (j : ℕ) (hj : j ≤ 3) :
    Step.curl 2 p (locF p z) (magnetic p z (locF p z) (locV p z)) j -
      (coeffs p z).rot 3 j = rhs p.c p.M p.t z (p.x^2) p.y j := by
  interval_cases j
  · exact checkRot0 p z
  · exact checkRot1 p z
  · exact checkRot2 p z
  · exact checkRot3 p z

theorem identify {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {r : Remaining} {h : Ready u m} {pin : Pivot.PinneyCase m}
    (e : Normal m r) (a : Step.ThroughFour h pin r) :
    Identified h pin r :=
  identify_of_checks e a allRad allLon allVol allRot

theorem eleven {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {r : Remaining} {h : Ready u m} {pin : Pivot.PinneyCase m}
    (e : Normal m r) (a : Step.ThroughFour h pin r) :
    AllZero (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) :=
  eleven_of_checks e a allRad allLon allVol allRot

theorem seven {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {r : Remaining} {h : Ready u m} {pin : Pivot.PinneyCase m}
    (e : Normal m r) (a : Step.ThroughFour h pin r) :
    Seven (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) :=
  seven_of_checks e a allRad allLon allVol allRot

end QSR.Integration.Ord.Lead.Perm.Body.Four
