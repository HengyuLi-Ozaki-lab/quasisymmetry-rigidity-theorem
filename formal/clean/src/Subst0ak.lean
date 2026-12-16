import Symbols0ak
import Source0ak

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

theorem plug_valid (rot : Rotation h i) (r : Remaining) (van : m.lam=0)
    (j : ℕ) (hj : keep j=true) :
    Dual.Valid (tag h r i) i (focus h r j) (plug j) := by
  have v (w : Term55) := Dual.real i (pval_spec (tag h r i) (tag_ne h r i) w)
  have z := of_decide_eq_true hj
  rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|d|f
  · have k := (v u0).rot rot.sq
    rw [evalu0 rot r] at k
    exact k
  · exact Dual.real i (Correct.atom (tag h r i) 2)
  · exact Dual.real i (Correct.atom (tag h r i) 3)
  · exact Dual.real i (Correct.atom (tag h r i) 6)
  · exact Dual.real i (Correct.atom (tag h r i) 8)
  · exact Dual.real i (Correct.atom (tag h r i) 15)
  · have k := v v0
    rw [evalv0 h i r] at k
    exact k
  · obtain ⟨lo,hi⟩ := d
    interval_cases j
    · have k := v x0
      rw [evalx0 rot r] at k
      exact k
    · have k := v x1
      rw [evalx1 rot r] at k
      exact k
    · have k := v x2
      rw [evalx2 rot r] at k
      exact k
    · have k := v x3
      rw [evalx3 rot r] at k
      exact k
    · have k := v x4
      rw [evalx4 rot r] at k
      exact k
    · have k := v x5
      rw [evalx5 rot r] at k
      exact k
    · have k := v x6
      rw [evalx6 rot r] at k
      exact k
  obtain ⟨lo,hi⟩ := f
  interval_cases j
  · have k := (v t0).rot rot.sq
    rw [evalt0 rot r van] at k
    exact k
  · have k := (v t1).rot rot.sq
    rw [evalt1 rot r van] at k
    exact k
  · have k := (v t2).rot rot.sq
    rw [evalt2 rot r van] at k
    exact k
  · have k := (v t3).rot rot.sq
    rw [evalt3 rot r van] at k
    exact k
  · have k := (v t4).rot rot.sq
    rw [evalt4 rot r van] at k
    exact k
  · have k := (v t5).rot rot.sq
    rw [evalt5 rot r van] at k
    exact k
  · have k := (v t6).rot rot.sq
    rw [evalt6 rot r van] at k
    exact k

theorem validF (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    Dual.Valid (tag h r i) i (pval (focus h r) sourceF) kernelF :=
  legal_eval (tag_ne h r i) rot.sq (plug_valid rot r van) sourceF keepF

end QSR.Integration.Ord.AxisField.Lower.Four0ak
