import Witness2z
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem calculate {F : Type} [_root_.Field F] [CharZero F] (a s t p f z d g η : F)
    (sq : s^2 = -4*a^2) (nz : z≠0) (ne : η≠0) (ns : s≠0) :
    let N := p + z⁻¹*d
    let D := f - 2*p^2 + z⁻¹*g - p*(z⁻¹*d) - (z⁻¹*d)^2
    firstP2j a 0 0 0 t 0 0 0 0 p f 0 s z d g 0 / η =
     4*t*z^2*((D-(2-N)*N-p*(s*t*z⁻¹-4*N)/4)/(η*z/s)) := by
  dsimp only [firstP2j]
  rw [show 4*a^2 = -(s^2) by linear_combination sq]
  conv_rhs => rw [div_div_eq_mul_div,←mul_div_assoc]
  rw [div_eq_div_iff ne (mul_ne_zero ne nz)]
  linear_combination -4*t*z*η*s*(g+2*p*d-2*d-p*s*t/4) * (inv_mul_cancel₀ nz)

theorem center_change (h : Ready u m) (s : ℂ) :
    let η := (X h)⁻¹
    let P := η^2*δ (X h)
    let Z := z2g h s
    η*δ (centre h s) = η^3*δ (δ (X h))-2*P^2+
      Z⁻¹*(η^2*δ (δ Z))-P*(Z⁻¹*(η*δ Z))-(Z⁻¹*(η*δ Z))^2 := by
  intro η P Z
  dsimp only [centre,P,η,Z]
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_inv,
    smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
  ring

end QSR.Integration.Ord.AxisField.Lower.Force2aa
