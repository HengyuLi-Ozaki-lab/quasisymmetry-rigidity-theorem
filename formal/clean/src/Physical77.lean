import Low77
import Slots77
import Value72
import Coords74
import Check77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem physical77 (rows : FieldRows h r) {w v : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (sx : Reduces O ((k h)⁻¹^2*X h) 0) (bd : η / (k h)⁻¹^2 ∈ O) :
    let k₀ := k h
    let a := realInclusion m.a
    let s := S74 h
    let p := δ (δ (W h))
    let q := δ p
    let r := δ q
    Reduces O (k₀⁻¹^4*η^2*(2*k₀^4*(s*q+p^2))) 0 ∧
    Reduces O (k₀⁻¹^4*η^3*(2*k₀^4*(s*r+3*p*q))) 0 ∧
    Reduces O (k₀⁻¹^2*η^4*(32*k₀^6*s^2*p^2 + 8*a^2*k₀^2*(p*r+q^2))) 0 := by
  have slots := slots77 h r co st g hw hu sx
  have P := low77 h r co st bd slots 4 2 _ p_ok77
  have D := low77 h r co st bd slots 4 3 _ d_ok77
  have G := low77 h r co st bd slots 2 4 _ g_ok77
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  let a := realInclusion m.a
  change Reduces O ((k h)⁻¹^4*η^2*(a^3*read55 h r originalP59 - read55 h r faceP77)) 0 at P
  change Reduces O ((k h)⁻¹^4*η^3*(a^3*δ (read55 h r originalP59) - read55 h r faceD77)) 0 at D
  change Reduces O ((k h)⁻¹^2*η^4*((4*a^5*read55 h r combo72 -
     a^3*read55 h r D77*δ (read55 h r originalP59)) - read55 h r faceG77)) 0 at G
  rw [hp,mul_zero,zero_sub,mul_neg] at P
  rw [hp,map_zero,mul_zero,zero_sub,mul_neg] at D
  rw [hp,map_zero,mul_zero,sub_zero,vanish72 h r rows,mul_zero,zero_sub,mul_neg] at G
  have P' := P.neg
  have D' := D.neg
  have G' := G.neg
  simp only [neg_neg,neg_zero] at P' D' G'
  have s := (readS74 h r).1
  have p : δ (δ (W h)) = read55 h r (z77 1) := (scaled_rates68 h 2).symm
  have q : δ (δ (δ (W h))) = read55 h r (z77 2) := (scaled_rates68 h 3).symm
  have y : δ (δ (δ (δ (W h)))) = read55 h r (z77 3) := (scaled_rates68 h 4).symm
  dsimp only
  rw [← s,y,q,p]
  exact ⟨P',D',G'⟩

end QSR.Integration.Ord.AxisField.Lower
