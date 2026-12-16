import Low78
import Slots78
import Value72
import Coords74
import Check78
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
 {ε : K}

theorem physical78 (rows : FieldRows h r) {w v : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (ne : ε ≠ 0) (hx : ε*X h = 1) (su : Reduces O (η/ε) 0) (bd : ε/(k h)⁻¹^2 ∈ O) :
    let k₀ := k h
    let a := realInclusion m.a
    let s := S74 h
    let p := δ (δ (W h))
    let q := δ p
    let r := δ q
    let x := X h
    let d := k₀⁻¹*δ^[2] k₀
    let f := k₀⁻¹*δ^[3] k₀
    let z := k₀⁻¹*δ^[4] k₀
    Reduces O (ε^2*η^2*(2*k₀^4*(s*q+p^2)+8*a^2*(x*f+d^2))) 0 ∧
    Reduces O (ε^2*η^3*(2*k₀^4*(s*r+3*p*q)+8*a^2*(x*z+3*d*f))) 0 ∧
    Reduces O (k₀⁻¹^2*ε*η^3*(-2*k₀^2*(-(x*r)-d*q+f*p+z*s))) 0 ∧
    Reduces O (ε^2*η^4*(2*k₀^4*(p*r+q^2)+8*a^2*(d*z+f^2))) 0 := by
  have slots := slots78 h r co st g hw hu hx
  have P := low78 h r co st ne su bd slots 0 2 2 _ p_ok78
  have D := low78 h r co st ne su bd slots 0 2 3 _ d_ok78
  have H := low78 h r co st ne su bd slots 2 1 3 _ h_ok78
  have G := low78 h r co st ne su bd slots 0 2 4 _ g_ok78
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  have hh : read55 h r originalH59 = 0 := hstar_read h r rows
  let a := realInclusion m.a
  simp only [pow_zero,one_mul,pow_one] at P D G H
  change Reduces O (ε^2*η^2*(a^3*read55 h r originalP59 - read55 h r faceP78)) 0 at P
  change Reduces O (ε^2*η^3*(a^3*δ (read55 h r originalP59) - read55 h r faceD78)) 0 at D
  change Reduces O ((k h)⁻¹^2*ε*η^3*(a*read55 h r originalH59 - read55 h r faceH78)) 0 at H
  change Reduces O (ε^2*η^4*((k h)^2*a^3*read55 h r combo72 - read55 h r faceG78)) 0 at G
  rw [hp,mul_zero,zero_sub,mul_neg] at P
  rw [hp,map_zero,mul_zero,zero_sub,mul_neg] at D
  rw [hh,mul_zero,zero_sub,mul_neg] at H
  rw [vanish72 h r rows,mul_zero,zero_sub,mul_neg] at G
  have P' := P.neg
  have D' := D.neg
  have H' := H.neg
  have G' := G.neg
  simp only [neg_neg,neg_zero] at P' D' H' G'
  obtain ⟨s,x,_,_⟩ := readS74 h r
  have p : δ (δ (W h)) = read55 h r (z77 1) := (scaled_rates68 h 2).symm
  have q : δ (δ (δ (W h))) = read55 h r (z77 2) := (scaled_rates68 h 3).symm
  have y : δ (δ (δ (δ (W h)))) = read55 h r (z77 3) := (scaled_rates68 h 4).symm
  dsimp only
  rw [← s,← x,y,q,p]
  exact ⟨P',D',H',G'⟩

end QSR.Integration.Ord.AxisField.Lower
