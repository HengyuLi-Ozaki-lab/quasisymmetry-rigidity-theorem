import Witness2z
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

def torsionZ (h : Ready u m) (s : ℂ) :=
  z2g h s / algebraMap ℂ K s - algebraMap ℂ K s / 4 * (k h^2)⁻¹

def rel (h : Ready u m) (s : ℂ) :=
  -(algebraMap ℂ K s)^2 / 4 * (k h^2)⁻¹ * (z2g h s)⁻¹

def ampN (h : Ready u m) (s : ℂ) := (X h)⁻¹ * torsionZ h s

def centreN (h : Ready u m) (s : ℂ) :=
  First2z.P h + (torsionZ h s)⁻¹ * (X h)⁻¹ * δ (torsionZ h s)

def shiftN (h : Ready u m) (s : ℂ) :=
  ((X h)⁻¹*k h^2)*(torsionZ h s)⁻¹ - 4*centreN h s

theorem torsion_eq (h : Ready u m) (s : ℂ) (ns : algebraMap ℂ K s ≠ 0)
    (sq : s^2 = -4*(m.a:ℂ)^2) :
    let a := realInclusion m.a
    let S := algebraMap ℂ K s
    let i := 2*a/S
    i^2= -1 ∧ torsionZ h s = inc (torsion h)/i-X h+W h+i*realInclusion m.lam/2 := by
  intro a S i
  have ss : S^2= -4*a^2 := by
    unfold S
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow];rfl
  have nz : S ≠ 0 := ns
  have isq : i^2 = -1 := by
    unfold i
    rw [div_pow,div_eq_iff (pow_ne_zero 2 nz)]
    linear_combination ss
  refine ⟨isq,?_⟩
  have hi : i ≠ 0 := by intro h0; rw [h0] at isq; norm_num at isq
  have ie : i⁻¹= -i := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -isq
  have eq := (tlaw2q h).1
  rw [div_eq_mul_inv (inc (torsion h)),ie]
  change (y2g h-S*(X h-W h))/S-S/4*(k h^2)⁻¹ = _
  unfold i
  apply mul_left_cancel₀ nz
  rw [div_eq_mul_inv,div_eq_mul_inv (2*a)]
  simp only [mul_add,mul_sub]
  generalize (k h ^ 2)⁻¹ = l at *
  change 2*a*inc (torsion h)=a*realInclusion m.lam-a^2*l-y2g h at eq
  linear_combination eq - l/4*ss +
    (y2g h-S*X h+S*W h+2*a*inc (torsion h)-a*realInclusion m.lam)*(mul_inv_cancel₀ nz)

theorem factor (h : Ready u m) (s : ℂ) (ns : algebraMap ℂ K s ≠ 0) (nz : z2g h s ≠ 0) :
    torsionZ h s = (z2g h s / algebraMap ℂ K s)*(1+rel h s) := by
  unfold torsionZ rel
  let S := algebraMap ℂ K s
  rw [div_eq_mul_inv (z2g h s)]
  linear_combination S/4*(k h^2)⁻¹ * ((z2g h s) * (mul_inv_cancel₀ ns) * (z2g h s)⁻¹ + (mul_inv_cancel₀ nz))

theorem ratio (h : Ready u m) (s : ℂ) (ns : algebraMap ℂ K s ≠ 0)
    (nz : z2g h s ≠ 0) (nx : (X h)⁻¹ ≠ 0) :
    let T := (X h)⁻¹*k h^2
    let S := algebraMap ℂ K s
    rel h s / First2x.amp h s = (-S/4)*(S*T*(z2g h s)⁻¹)^2/T^3 := by
  intro T S
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nt : T≠0 := mul_ne_zero nx (pow_ne_zero 2 nk)
  have na : First2x.amp h s ≠ 0 := div_ne_zero (mul_ne_zero nx nz) ns
  apply (div_eq_div_iff na (pow_ne_zero 3 nt)).mpr
  unfold rel First2x.amp
  rw [div_eq_mul_inv ((X h)⁻¹*z2g h s)]
  unfold T S
  let U := algebraMap ℂ K s
  let Z := z2g h s
  let a := -U^2/4 * ((X h)⁻¹*k h^2)^2 * (X h)⁻¹ * Z⁻¹
  linear_combination a * (inv_mul_cancel₀ (pow_ne_zero 2 nk)) -
    a * (Z * Z⁻¹ * (mul_inv_cancel₀ ns) + (mul_inv_cancel₀ nz))

end QSR.Integration.Ord.AxisField.Lower.ChangeI
