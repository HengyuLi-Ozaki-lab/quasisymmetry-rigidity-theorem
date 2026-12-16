import Coords73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) (4*x^2-6*x*y+8*y^2))
    (he : Reduces O (η^2 * δ (y68 h)) (2*x*y-2*y^2))

theorem pair73 {l : K} {α β : ResidueField O} (nk : k h ≠ 0)
    (sa : Reduces O (η^3/l) α) (sb : Reduces O ((k h)⁻¹^4/l) β)
    {A B : K} {a b : ResidueField O} (ra : Reduces O (η*A) a)
    (rb : Reduces O (η^4*B) b) :
    Reduces O ((k h)⁻¹^4 * η^4/l * (k h ^4*A+B)) (α*a+β*b) := by
  convert (sa.mul ra).add (sb.mul rb) using 1
  rw [mul_add,show (k h)⁻¹^4 * η^4/l * (k h^4*A) =
      ((k h)⁻¹*k h)^4*(η^3/l*(η*A)) by ring,inv_mul_cancel₀ nk,one_pow,one_mul]
  ring

include co g hx in
theorem carry73 {l : K} {α β a b d e : ResidueField O}
    (sa : Reduces O (η^3/l) α) (sb : Reduces O ((k h)⁻¹^4/l) β)
    (A : Rate73 h O η 1 a d) (B : Rate73 h O η 4 b e)
    (q : α*a + β*b = 0) : α*(4*x*a+d)+β*e=0 := by
  obtain ⟨p,mp,rp,dp⟩ := A
  obtain ⟨q₀,mq,rq,dq⟩ := B
  rw [pow_one] at rp
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have u := pair73 h nk sa sb rp rq
  rw [q] at u
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mem : k h ∈ intrinsic h := lo (first_coords h).1
  have small := Rate73.small g (add_mem (mul_mem (pow_mem mem 4) mp) mq) u
  have r4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have v := (sa.mul (((r4.mul hx).mul rp).add dp)).add (sb.mul dq)
  apply v.unique
  have dk : δ (k h) = k h*X h := (mul_div_cancel₀ _ nk).symm
  have dk4 : δ (k h^4) = k h^4 * (4*X h) := by
    rw [show (4:ℕ)=2+2 by decide,pow_add,pow_two]
    simp only [Derivation.leibniz,smul_eq_mul,dk]
    ring
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dk4] at small
  convert small using 1
  rw [show (k h)⁻¹^4 * η^4 / l * η * (k h^4 * δ p + p * (k h^4 * (4*X h)) + δ q₀) =
       ((k h)⁻¹*k h)^4*(η^3/l * (4*(η*X h)*(η*p)+η^2*δ p)) +
       (k h)⁻¹^4/l*(η^5*δ q₀) by ring,inv_mul_cancel₀ nk,one_pow,one_mul]

end QSR.Integration.Ord.AxisField.Lower
