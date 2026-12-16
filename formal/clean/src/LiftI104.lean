import Data103

/-! Lift branch I through the nonzero product G(V-1)(B+T)/E.
No individual leading rate of the three small factors is prescribed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

theorem liftI104 {O : ValuationSubring K} (co : ConstantsIn O) {T V G B E : K}
    (rt : Reduces O T (-1)) (rv : Reduces O V 1) (rb : Reduces O B 0)
    (pm : Reduces O ((V-1)*(2*B+G*T+2*T*(T+1))/E) (j103 0 (-1) 0))
    (gh : Reduces O (G*(V-1)*(B+T)/E) (next103 1 0 (-1) 0)) :
    G≠0 ∧ Reduces O ((2*B+G*T+2*T*(T+1))/G) 1 ∧ Reduces O (E/G) 0 := by
  have one : Reduces O 1 1 := by simpa only [map_one] using co.specialize (1:ℂ)
  have cj : j103 (0:ResidueField O) (-1) 0 = 1 := by unfold j103; ring
  have cn : next103 (1:ResidueField O) 0 (-1) 0 = -1 := by unfold next103 j103; ring
  rw [cj] at pm
  rw [cn] at gh
  have bt := rb.add rt
  rw [zero_add] at bt
  have n : (-1:ResidueField O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have key := gh.div bt n
  rw [div_self n,← div_mul_eq_mul_div (G*(V-1)),mul_div_cancel_right₀ _ (bt.nonzero n)] at key
  have nk := key.nonzero one_ne_zero
  obtain ⟨gp,ne⟩ := div_ne_zero_iff.mp nk
  have ng := left_ne_zero_of_mul gp
  refine ⟨ng,?_,?_⟩
  · have m := pm.div key one_ne_zero
    rw [div_one] at m
    convert m using 1
    apply (eq_div_iff nk).2
    rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ ng,mul_comm]
  · have r := (rv.sub one).div key one_ne_zero
    rw [sub_self,zero_div] at r
    convert r using 1
    apply (eq_div_iff nk).2
    rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ ng,mul_div_cancel_left₀ _ ne]

end QSR.Integration.Ord.AxisField.Lower
