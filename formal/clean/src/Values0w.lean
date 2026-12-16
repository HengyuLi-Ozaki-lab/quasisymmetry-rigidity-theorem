import Results0w
import Shape0w
import Final0v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {w x d e t f j o : ResidueField O}

theorem correctness (h : Ready u m) (r : Remaining)
    {τ : ℕ → Term55} {ρ : ℕ → ResidueField O}
    (map : ∀ i, Reduces O (readW0q h r (τ i)) (ρ i)) (q : Expr68) :
    Reduces O (readW0q h r (q.term τ)) (q.read ρ) := by
  induction q with
  | atom i => exact map i
  | lit n => exact num O n
  | neg _ ih => exact ih.neg
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | pow _ n ih => exact ih.pow n

theorem allRed (r : Remaining) (co : ConstantsIn O)
    (rw : Reduces O (W h) w)
    (rx : Reduces O (X h) x)
    (rd : Reduces O (δ (X h)) d)
    (re : Reduces O (δ (δ (X h))) e)
    (rt : Reduces O (torque h/k h) t)
    (rf : Reduces O (δ (torque h)/k h) f)
    (rj : Reduces O (δ (δ (torque h))/k h) j)
    (ro : Reduces O (δ (δ (δ (torque h)))/k h) o) :
    Reduces O (readW0q h r (allCode.term source))
      (allShape (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
        (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ))
        w x d e t f j o) := by
  apply correctness
  intro i
  by_cases lt : i < 13
  · interval_cases i
    · exact co.specialize (m.a:ℂ)
    · exact co.specialize (m.b:ℂ)
    · exact co.specialize (m.lam:ℂ)
    · exact co.specialize (r.p₂ 0:ℂ)
    · exact co.specialize (r.p₂ 1:ℂ)
    · exact co.specialize (r.p₂ 2:ℂ)
    · exact rw
    · exact rx
    · exact rd
    · exact re
    · exact rt
    · exact rf
    · exact rj
  · have eq (z : ℕ) (hz : z < 13) : i ≠ z := by omega
    simp only [source,fill,if_neg (eq 0 (by decide)),if_neg (eq 1 (by decide)),
      if_neg (eq 2 (by decide)),if_neg (eq 3 (by decide)),if_neg (eq 4 (by decide)),
      if_neg (eq 5 (by decide)),if_neg (eq 6 (by decide)),if_neg (eq 7 (by decide)),
      if_neg (eq 8 (by decide)),if_neg (eq 9 (by decide)),if_neg (eq 10 (by decide)),
      if_neg (eq 11 (by decide)),if_neg (eq 12 (by decide))]
    exact ro

end QSR.Integration.Ord.AxisField.Lower.Fast0w
