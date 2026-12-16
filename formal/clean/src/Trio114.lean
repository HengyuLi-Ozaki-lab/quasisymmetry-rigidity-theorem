import Basis114
import Projection114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 43000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem trio114 {co : ConstantsIn O} {v b d : ResidueField O} {i : ℂ}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let G := a*ρ/(2*(k h)⁻¹^2*J)
    let D := disc94 h r
    let I := algebraMap ℂ K i
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let X := read55 h r xP114
    let Y := read55 h r yP114
    let q := read55 h r cP114
    let R := read55 h r xH114
    let S := read55 h r yH114
    let M := read55 h r xG114
    let N := read55 h r yG114
    2*a*(ρ^1*read55 h r linP114/D/Z) =
      2*(X-I*Y)/Z*G+2*(X+I*Y)/Z*(J/Z)*G+4*q/Z^2*G ∧
    -2*I*a*(ρ^2*read55 h r linH114/D/Z) =
      2*(-I)*(R-I*S)/Z*G+2*(-I)*(R+I*S)/Z*(J/Z)*G*T ∧
    2*a*(ρ^3*read55 h r linG114/D/Z) =
      2*(M-I*N)/Z*G*V+2*(M+I*N)/Z*(J/Z)*G*U := by
  intro a Z J ρ G D I T V U X Y q R S M N
  obtain ⟨_,_,_,_,nd,_,_,_,_,_,nz,nj,_,_,_,rate,_⟩ := id chart
  have dz := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have p := proj114 h r chart 0 1 X Y q
  have l := proj114 h r chart 1 (-I) R S 0
  have b := proj114 h r chart 2 1 M N 0
  dsimp only at p l b
  simp only [Nat.zero_add,Function.iterate_zero_apply,pow_zero,mul_one,one_mul,
    div_self nz,div_self nj] at p
  simp only [one_add_one_eq_two,Function.iterate_one, pow_one,
    div_mul_cancel₀ _ dz,div_self nz,mul_zero,zero_div,zero_mul,mul_one,add_zero] at l
  rw [show -2*I=2*(-I) by ring]
  simp only [mul_one,mul_zero,zero_div,zero_mul,add_zero] at b
  exact ⟨p,l,b⟩

end QSR.Integration.Ord.AxisField.Lower

