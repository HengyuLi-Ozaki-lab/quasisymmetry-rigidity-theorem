import Assembly125

/-! Exact derivative of the corrected cubic. The rates of x, y and z
are kept as derivatives throughout. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5300000
set_option maxRecDepth 14000

theorem identity126 {ρ G x y z : K} (ng : G ≠ 0) (hy : y*z=1) :
    let C := 11+32*x+y*x*(1+2*x)
    let B := 19*x+30*x^2-13*z
    let S := C+G*B
    let X := (ρ*δ x/G-(z+x+2*x^2)/2)/G
    let Y := (ρ*δ y/G-y)/G
    let J := (ρ*δ G/G-1)/G
    pol124 x y/G = 2*y*(ρ*δ S/G^2-((32+y*(1+4*x))*X+x*(1+2*x)*Y+J*B+
      (19+60*x)*(ρ*δ x/G)-13*(ρ*δ z/G)))+(6*x+4)*y*(C/G) := by
  intro C B S X Y J
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have dS : δ S = ((32+y*(1+4*x))*δ x+x*(1+2*x)*δ y+δ G*B)
      + G*((19+60*x)*δ x-13*δ z) := by
    have d₂ : δ (2:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 2
    have d₁₁ : δ (11:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 11
    have d₃₂ : δ (32:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 32
    have d₁₉ : δ (19:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 19
    have d₃₀ : δ (30:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 30
    have d₁₃ : δ (13:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 13
    dsimp only [S,C,B]
    simp only [pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
      Derivation.map_one_eq_zero,d₂,d₁₁,d₃₂,d₁₉,d₃₀,d₁₃]
    ring
  have scale : ρ*δ S/G^2 =
      ρ*((32+y*(1+4*x))*δ x+x*(1+2*x)*δ y+δ G*B)/G^2+
      ρ*((19+60*x)*δ x-13*δ z)/G := by
    rw [dS,mul_add,add_div,mul_left_comm ρ G,pow_two,mul_div_mul_left _ _ ng]
  rw [scale]
  dsimp only [X,Y,J,B,C,pol124]
  linear_combination -(6+y*(1+4*x))/G*hy

end QSR.Integration.Ord.AxisField.Lower
