import Assembly81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

/-- The homogeneous fast equations at the radial position.
No existence or lifting statement for an original mark is assumed. -/
theorem escape83 {F : Type} [Field F] [CharZero F] {d p q : F}
    (G : 4*d^4 + 4*d^2*p^2 - 4*d*p*q + q^2 = 0)
    (B : 53*d^4 + 54*d^2*p^2 - 20*d*p*q + p^4 + q^2 = 0)
    (B₁ : 159*d^5 + 170*d^3*p^2 - 160*d^2*p*q + 11*d*p^4 + 19*d*q^2 - 12*p^3*q = 0) :
    d^2+p^2=0 ∧ q=0 := by
  have A : (d^2+p^2)*(49*d^2+p^2) = 16*d*p*q := by
    linear_combination B - G
  have C : q^2*4 = (d^2+p^2)*(33*d^2+p^2) := by
    linear_combination 4*G - A
  have null : d^2+p^2=0 := by
    by_contra nn
    have f : 697*d^4+124*d^2*p^2+3*p^4=0 := by
      apply mul_left_injective₀ nn
      linear_combination 3*(7*d^2+p^2)*A - 4*d*B₁ + 76*d^2*G
    have g : 2401*d^6+387*d^4*p^2+35*d^2*p^4+p^6=0 := by
      apply mul_left_injective₀ nn
      linear_combination ((d^2+p^2)*(49*d^2+p^2)+16*d*p*q)*A + 64*d^2*p^2*C
    have e : p^8=0 := by
      apply mul_left_injective₀ (by norm_num : (76734464 : F) ≠ 0)
      linear_combination -(9275641641*d^4+1153073426*d^2*p^2+101008681*p^4)*f +
        (2692678977*d^2+379760507*p^2)*g
    have z : p=0 := by
      by_contra nz
      exact pow_ne_zero 8 nz e
    subst p
    have dd : d^4=0 := by linear_combination f/697
    have dz : d=0 := by
      by_contra nz
      exact pow_ne_zero 4 nz dd
    exact nn (by rw [dz];ring)
  refine ⟨null,?_⟩
  rw [null,zero_mul] at C
  by_contra nz
  exact mul_ne_zero (pow_ne_zero 2 nz) (by norm_num) C

end QSR.Integration.Ord.AxisField.Lower
