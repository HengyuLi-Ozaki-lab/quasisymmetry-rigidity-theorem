import JetsBase68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem product_rates68 {f g : K} (p : δ f = f*g) :
    δ (δ f) = f*(g^2 + δ g) ∧ δ (δ (δ f)) = f*(g^3 + 3*g*δ g + δ (δ g)) := by
  have p2 : δ (δ f) = f*(g^2 + δ g) := by
    rw [p,Derivation.leibniz,smul_eq_mul,smul_eq_mul,p]
    ring
  refine ⟨p2,?_⟩
  rw [p2,pow_two]
  simp only [Derivation.leibniz,Derivation.map_add,smul_eq_mul,p]
  ring

theorem error_rates68 :
    δ (error68 h) =
      δ (δ (W h)) + 2*W h*δ (W h) + 2*δ (U h) ∧
    δ (δ (error68 h)) =
      δ (δ (δ (W h))) + 2*δ (W h)^2 + 2*W h*δ (δ (W h)) + 2*δ (δ (U h)) ∧
    δ (δ (δ (error68 h))) =
      δ (δ (δ (δ (W h)))) + 6*δ (W h)*δ (δ (W h)) + 2*W h*δ (δ (δ (W h))) +
        2*δ (δ (δ (U h))) := by
  have two : δ 2 = 0 := Fast.derivative_numeral δ 2
  have dq : δ (q68 h) = 0 := by
    simp only [q68,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,zero_add]
  have r1 : δ (error68 h) = δ (δ (W h)) + 2*W h*δ (W h) + 2*δ (U h) := by
    simp only [error68,pow_two,Derivation.leibniz,Derivation.map_add,smul_eq_mul,two,dq]
    ring
  have r2 : δ (δ (error68 h)) = δ (δ (δ (W h))) + 2*δ (W h)^2 +
      2*W h*δ (δ (W h)) + 2*δ (δ (U h)) := by
    rw [r1]
    simp only [Derivation.leibniz,Derivation.map_add,smul_eq_mul,two]
    ring
  refine ⟨r1,r2,?_⟩
  rw [r2,pow_two]
  simp only [Derivation.leibniz,Derivation.map_add,smul_eq_mul,two]
  ring

theorem scaled_rates68 (n : ℕ) :
    algebraMap ℂ K (m.a:ℂ) * δ^[n] (j h) = δ^[n] (W h) := by
  induction n with
  | zero => exact (shear h).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih,
      Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,smul_eq_mul]

theorem shift_rates68 :
    δ (y68 h - 2*X h) = δ (y68 h) - 2*δ (X h) ∧
    δ (δ (y68 h - 2*X h)) = δ (δ (y68 h)) - 2*δ (δ (X h)) := by
  have two : δ 2 = 0 := Fast.derivative_numeral δ 2
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,two,mul_zero,add_zero,and_self]

end QSR.Integration.Ord.AxisField.Lower

