import CheckSecondW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {s a u : K}

theorem smallBatch (c : Base139 O σ) (h : Bound140 O σ (σ 9)) (j : SpanW4a O σ s)
    {p q r t v : Form65} (ep : Reduces O (p.eval σ) 0) (eq : Reduces O (q.eval σ) 0)
    (er : Reduces O (r.eval σ) 0) (et : Reduces O (t.eval σ) 0) (ev : Reduces O (v.eval σ) 0) :
    Tiny134 O s ((batch p q r t v).eval σ) := by
  have term {x y : K} (e : Reduces O x 0) (b : y/s ∈ O) : Tiny134 O s (y*x) := by
    rw [mul_comm]
    exact smallW4a e b
  exact ((term ep j.mt).add ((term eq (moveRatioW4a c.ng h.hx j.mt)).add
    ((term er (moveRatioW4a c.ng h.hv j.mt)).add
      (term ev (moveRatioW4a c.ng h.hb j.mt))))).add (term et j.mz)

theorem smallParts (c : Base139 O σ) (h : Bound140 O σ (σ 9))
    {p q r v : Form65} (ep : Tiny134 O s (p.eval σ)) (eq : Tiny134 O s (q.eval σ))
    (er : Tiny134 O s (r.eval σ)) (ev : Tiny134 O s (v.eval σ)) :
    Tiny134 O (σ 9*s) ((parts p q r v).eval σ) := by
  have term {x y : K} (e : Tiny134 O s x) (b : y/σ 9 ∈ O) : Tiny134 O (σ 9*s) (y*x) := by
    rw [mul_comm (σ 9),mul_comm y]
    exact tinyProductW4a e b
  exact (term ep h.ha).add ((term eq h.hx).add ((term er h.hv).add (term ev h.hb)))

theorem estimate (co : ConstantsIn O) (c : Base139 O σ) (h : Bound140 O σ (σ 9))
    (j : SpanW4a O σ s) :
    Tiny134 O (σ 9*s) (driftE.eval σ - valueE.eval σ) := by
  have e := exact_spec133 c.sq _ matchSecond
  rw [testE,read_sub,read_sub] at e
  rw [sub_eq_zero.mp e]
  unfold errorE
  apply smallParts c h
  all_goals apply smallBatch c h j
  all_goals exact noise_zero139 co c _ _ _ _ _ _

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

