import Data103

/-! The branch-II quotients are only separated when the residues of
G and V - 1 are both nonzero. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

theorem caseII103 {O : ValuationSubring K} (co : ConstantsIn O)
    {T V G B E : K} {g : ResidueField O} (ng : g ≠ 0) (ng' : g ≠ -1)
    (rv : Reduces O V (-g)) (rg : Reduces O G g)
    (pm : Reduces O ((V-1)*(2*B+G*T+2*T*(T+1))/E) (j103 0 0 g))
    (gh : Reduces O (G*(V-1)*(B+T)/E) (next103 (-g) 0 0 g)) :
    Reduces O ((2*B+G*T+2*T*(T+1))/E) 1 ∧ Reduces O ((B+T)/E) 6 := by
  have one : Reduces O 1 1 := by simpa only [map_one] using co.specialize (1:ℂ)
  have np : -g-1 ≠ 0 := by
    intro h
    apply ng'
    linear_combination -h
  have rp := rv.sub one
  have ngp := mul_ne_zero ng np
  have rgp := rg.mul rp
  have m := pm.div rp np
  have q := gh.div rgp ngp
  have cj : j103 0 0 g = -g-1 := by unfold j103; ring
  have cn : next103 (-g) 0 0 g = g*(-g-1)*6 := by
    unfold next103 j103
    ring
  rw [mul_div_assoc (V-1),mul_div_cancel_left₀ _ (rp.nonzero np),cj,div_self np] at m
  rw [mul_div_assoc (G*(V-1)),mul_div_cancel_left₀ _ (rgp.nonzero ngp),cn,
    mul_div_cancel_left₀ _ ngp] at q
  exact ⟨m,q⟩

end QSR.Integration.Ord.AxisField.Lower
