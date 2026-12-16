import RunW4o
import PropagateW4o
import LiteW4o
import CheckHW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

theorem gains (h : Marks R A d τ localTag) (sq : τ 0^2 = -1) :
    Improved R A d τ lightSpeeds := by
  intro j hj
  have jt : j < 16 := by
    by_contra k
    simp only [localTag, if_neg (show j≠9 by omega), if_neg (show j≠10 by omega),
      if_neg (show ¬(j=12 ∨ j=14 ∨ j=15) by omega),decide_eq_true_eq] at hj
    exact k hj
  interval_cases j
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact (show Fil R A d 1 1 (((0:ℤ):K)-((0:ℤ):K)) from by rw [sub_self];exact Fil.zero _ _ _ _ _)
  · exact readDelta (i:=2) (j:=1) h sq okAv (by decide +kernel)
  · exact readDelta (i:=1) (j:=2) h sq okDv (by decide +kernel)
  · exact readDelta (i:=1) (j:=1) h sq okWv (by decide +kernel)
  · exact readDelta (i:=2) (j:=2) h sq okXv (by decide +kernel)
  · exact readDelta (i:=1) (j:=1) h sq okEv (by decide +kernel)
  · exact readDelta (i:=2) (j:=2) h sq okZv (by decide +kernel)
  · exact readDelta (i:=2) (j:=2) h sq okPv (by decide +kernel)

theorem Rule.light (h : Rule R A d r s τ)
    (cl : ∀ x, Fil R A d 3 3 x → Fil R A d 3 3 (r*δ x))
    (q : Fil R A d 3 3 (lowQ.eval τ)) :
    Fil R A d 3 3 (lowJ.eval τ) := by
  have old := h.ascend cl (f:=lowQ) (by decide +kernel) q
  have g := old.sub (q.mul (permitted h.pts.member shift (by decide +kernel)))
  change Fil R A d 3 3
    ((diff131 speeds lowQ).eval τ + shift.eval τ*lowQ.eval τ-shift.eval τ*lowQ.eval τ) at g
  rw [add_sub_cancel_right] at g
  have e₀ := g.sub (dropTerms h.pts (gains h.pts h.sq) lowQ goodLow)
  rw [sub_sub_cancel] at e₀
  have t := q.mul (permitted h.pts.member ss (by decide +kernel))
  exact h.reduce okJsmall ((e₀.add t).add t) (h.pts.check shortJ goodCut)

theorem Rule.certificate (h : Rule R A d r s τ)
    (cl : ∀ x, Fil R A d 3 3 x → Fil R A d 3 3 (r*δ x)) :
    Fil R A d 3 3 (loG.eval τ) ∧ Fil R A d 3 3 (lowQ.eval τ) ∧ Fil R A d 3 3 (lowJ.eval τ) := by
  have g := h.reduce rowG (h.ascend cl (f:=loF) (by decide +kernel) h.start) (h.pts.check cutG gradecutG)
  have v := h.reduce rowH (h.ascend cl (f:=loG) (by decide +kernel) g) (h.pts.check cutH gradecutH)
  have q := h.cancel okQsmall g v
  exact ⟨g,q,h.light cl q⟩

end Face4o
end QSR.Integration.Ord.AxisField.Lower
