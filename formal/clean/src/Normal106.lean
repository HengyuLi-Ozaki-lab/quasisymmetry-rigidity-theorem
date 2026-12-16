import Rows106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem normal106 {σ : K} {co : ConstantsIn O} {v b d : ResidueField O}
    {i : ℂ} (chart : Chart95 h r O co v η i b d)
    (n : ℕ) (f : K) (lo : Small106 h r O η σ n f) :
    let Z := big95 h i
    let ρ := Z/δ Z
    Reduces O ((ρ^n*f/disc94 h r/Z)/σ) 0 := by
  intro Z ρ
  letI : CharZero (ResidueField O) := co.characteristic
  unfold Small106 at lo
  have nk := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  obtain ⟨_,_,_,nx,nd,_,_,_,_,_,nz,_,rz,_,_,rate,_⟩ := chart
  have scale : Reduces O (η/ρ) d := by
    rw [show ρ=Z/δ Z from rfl,div_div_eq_mul_div]
    exact rate
  obtain ⟨nh,nr⟩ := div_ne_zero_iff.mp (scale.nonzero nd)
  have div := lo.div (rz.mul (scale.pow n))
    (mul_ne_zero (mul_ne_zero two_ne_zero nx) (pow_ne_zero n nd))
  rw [zero_div] at div
  change Reduces O (((((k h)⁻¹^2*η^n*f)/disc94 h r)/σ)/((k h)⁻¹^2*Z*(η/ρ)^n)) 0 at div
  convert div using 1
  have nZ : Z ≠ 0 := nz
  have val : (k h)⁻¹^2*Z*(η/ρ)^n ≠ 0 :=
    mul_ne_zero (mul_ne_zero nk nZ) (pow_ne_zero _ (div_ne_zero nh nr))
  apply (eq_div_iff val).mpr
  have p : ρ^n*(η/ρ)^n = η^n := by
    rw [← mul_pow,mul_div_cancel₀ _ nr]
  calc
    _ = (k h)⁻¹^2 * (ρ^n*(η/ρ)^n) * f/disc94 h r/σ * (Z/Z) := by ring
    _ = _ := by rw [div_self nZ,mul_one,p]

end QSR.Integration.Ord.AxisField.Lower

