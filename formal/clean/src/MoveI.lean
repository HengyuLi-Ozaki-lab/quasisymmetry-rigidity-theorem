import ChartI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChangeI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem rateN (h : Ready u m) (s : ℂ) (hx : (X h)⁻¹*X h = 1) :
    (X h)⁻¹*δ (torsionZ h s) =
      ((X h)⁻¹*δ (z2g h s))/algebraMap ℂ K s + 2*(algebraMap ℂ K s/4)*(k h^2)⁻¹ := by
  let j := algebraMap ℂ K s
  have cj : δ j = 0 := Derivation.map_algebraMap _ _
  have four : δ (4:K)=0 := Fast.derivative_numeral δ 4
  have le := (invlaw2q h).1
  change (X h)⁻¹*δ (z2g h s/j-j/4*(k h^2)⁻¹)=((X h)⁻¹*δ (z2g h s))/j+2*(j/4)*(k h^2)⁻¹
  simp only [div_eq_mul_inv, map_sub, Derivation.leibniz, Derivation.leibniz_inv,
    smul_eq_mul,cj,four,le]
  linear_combination 2*(j/4)*(k h^2)⁻¹*hx

theorem change_centre (h : Ready u m) (s : ℂ) (hx : (X h)⁻¹*X h = 1)
    (ns : algebraMap ℂ K s ≠ 0) (nz : z2g h s ≠ 0) (nr : 1+rel h s ≠ 0) :
    centreN h s - centre h s =
      rel h s*(First2z.P h-centre h s-2)/(1+rel h s) := by
  have r := rateN h s hx
  let z := z2g h s
  let u := algebraMap ℂ K s
  let a := rel h s
  let U := (X h)⁻¹*δ z
  have e : 2*(u/4)*(k h^2)⁻¹ = -2*a*(z/u) := by
    unfold a rel z u
    rw [div_eq_mul_inv (z2g h s)]
    linear_combination -(algebraMap ℂ K s)/2*(k h^2)⁻¹ *
      ((z2g h s)*(z2g h s)⁻¹ * (mul_inv_cancel₀ ns) + (mul_inv_cancel₀ nz))
  change First2z.P h + (torsionZ h s)⁻¹*(X h)⁻¹*δ (torsionZ h s) -
      (First2z.P h+z⁻¹*(X h)⁻¹*δ z) =
      a*(First2z.P h-(First2z.P h+z⁻¹*(X h)⁻¹*δ z)-2)/(1+a)
  rw [mul_assoc _ _ (δ (torsionZ h s)),r, factor h s ns nz,e]
  have nn : (1+a)≠0 := nr
  have h1 : z ≠ 0 := nz
  rw [mul_assoc z⁻¹]
  change First2z.P h + (z/u*(1+a))⁻¹*(U/u+ -2*a*(z/u)) -
      (First2z.P h+z⁻¹*U) =
      a*(First2z.P h-(First2z.P h+z⁻¹*U)-2)/(1+a)
  have h2 : u≠0 := ns
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  linear_combination (z⁻¹*U-2*a)*(1+a)⁻¹*(mul_inv_cancel₀ h2) -
    2*a*(1+a)⁻¹*u*u⁻¹*(mul_inv_cancel₀ h1) + z⁻¹*U*(mul_inv_cancel₀ nn)

theorem change_shift (h : Ready u m) (s : ℂ)
    (ns : algebraMap ℂ K s ≠ 0) (nz : z2g h s ≠ 0) (nr : 1+rel h s ≠ 0) :
    shiftN h s - First2x.shift h s =
      -(algebraMap ℂ K s*((X h)⁻¹*k h^2)*(z2g h s)⁻¹)*rel h s/(1+rel h s) -
        4*(centreN h s-centre h s) := by
  unfold shiftN First2x.shift
  rw [factor h s ns nz]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  linear_combination ((X h)⁻¹*k h^2)*algebraMap ℂ K s*(z2g h s)⁻¹*(mul_inv_cancel₀ nr)

end QSR.Integration.Ord.AxisField.Lower.ChangeI
