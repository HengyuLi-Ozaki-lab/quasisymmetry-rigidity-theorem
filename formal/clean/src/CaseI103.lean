import Data103
/-! At the first limiting motion compare the two measured products
without dividing by any of the possibly vanishing residue factors. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000

theorem caseI103 {O : ValuationSubring K} (co : ConstantsIn O)
    {T V G B E : K} {g : ResidueField O}
    (rt : Reduces O T (-1-g)) (rv : Reduces O V 1)
    (rg : Reduces O G g) (rb : Reduces O B 0)
    (pm : Reduces O ((V-1)*(2*B+G*T+2*T*(T+1))/E) (j103 0 (-1-g) g))
    (gh : Reduces O (G*(V-1)*(B+T)/E) (next103 1 0 (-1-g) g)) :
    g=0 ∨ g= -1 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rm := ((two.mul rb).add (rg.mul rt)).add ((two.mul rt).mul (rt.add (Reduces.one O)))
  have lhs := (gh.mul rm).mul rv
  have rhs := (pm.mul (rg.mul (rb.add rt))).mul rv
  have eq : G*(V-1)*(B+T)/E*(2*B+G*T+2*T*(T+1)) =
      (V-1)*(2*B+G*T+2*T*(T+1))/E*(G*(B+T)) := by ring
  rw [eq] at lhs
  have same := lhs.unique rhs
  have vanish : 2*g^2*(g+1)^2=0 := by
    dsimp only [next103,j103] at same
    linear_combination same
  rcases mul_eq_zero.mp vanish with first | second
  · exact .inl (sq_eq_zero_iff.mp ((mul_eq_zero.mp first).resolve_left two_ne_zero))
  · exact .inr (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp second))

end QSR.Integration.Ord.AxisField.Lower
