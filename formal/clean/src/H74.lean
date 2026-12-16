import P74
import Coords74
import Check74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η*X h) x) (hy : Reduces O (η*y68 h) 0)
    (hd : Reduces O (η^2*δ (X h)) (4*x^2)) (he : Reduces O (η^2*δ (y68 h)) 0)
    {l : K} {u₀ f : ResidueField O}
    (ra : Reduces O (η/l) u₀) (rb : Reduces O ((k h)⁻¹/l) f)

include co st g hw hu ra rb in
theorem h74 (rows : FieldRows h r) :
    Reduces O (((η/l)^4 * read55 h r rh74 +
      (η/l)^2*((k h)⁻¹/l)^2*(η^2*read55 h r rb74))+
      ((k h)⁻¹/l)^4*(η^4*read55 h r partB73)) 0 := by
  have z := low74 h r co (slots70 h r co st g (as_member hw) (as_member hu)) 6 ((η/l)^4) _
    rowH74 (by
      intro d i e v m
      simp only [weight74,if_false,Bool.false_eq_true,Bool.and_eq_true,Nat.ble_eq] at e
      exact gapH74 st (as_member rb) (as_member ra) e.1 e.2 m)
  let A := read55 h r rh74
  let B₀ := read55 h r rb74
  let C := read55 h r partB73
  change Reduces O ((k h)⁻¹^6 * (η/l)^4 *
    (read55 h r HP74 - ((k h^6*A+k h^4*B₀)+k h^2*C))) 0 at z
  rw [vanish74 h r rows,zero_sub,mul_neg] at z
  have y := z.neg
  rw [neg_neg,neg_zero] at y
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  convert y using 1
  change (η/l)^4 * A + (η/l)^2*((k h)⁻¹/l)^2*(η^2*B₀)+((k h)⁻¹/l)^4*(η^4*C) = _
  rw [show (k h)⁻¹^6 * (η/l)^4 * ((k h^6*A+k h^4*B₀)+k h^2*C) =
    (((k h)⁻¹*k h)^6*((η/l)^4*A)+((k h)⁻¹*k h)^4*((η/l)^2*((k h)⁻¹/l)^2*(η^2*B₀)))+
    ((k h)⁻¹*k h)^2*(((k h)⁻¹/l)^4*(η^4*C)) by ring,inv_mul_cancel₀ nk,one_pow,one_pow,
    one_pow,one_mul,one_mul,one_mul]

include co st g hw hu ra rb in
theorem level74 (rows : FieldRows h r) {s a c : ResidueField O}
    (rc : Reduces O (q68 h) c) (hs : Reduces O (S74 h) s) (ns : s ≠ 0)
    (nw : w ≠ 0)
    (b : Reduces O (η^2*read55 h r rb74) (48*a^2*s*x^2))
    (e : Reduces O (η^4*read55 h r partB73) (3840*a^2*s*x^4)) :
    ∃ z, Reduces O ((η/l)^4*J74 h) z ∧
      u₀^4*s^2*(-c-5*w^2+5*s)+13*s*w*z+48*(a^2*(u₀*f*x)^2)+3840*(a^2*(f*x)^4)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r5 : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have r13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  have y := h74 h r co st g hw hu ra rb rows
  rw [readH74] at y
  have const := (ra.pow 4).mul ((hs.pow 3).neg.mul
    ((rc.sub (r5.mul hs)).add (r5.mul (hw.pow 2))))
  have u := ((ra.pow 2).mul (rb.pow 2)).mul b
  have v := (rb.pow 4).mul e
  have den := (r13.mul hw).mul (hs.pow 2)
  have nz : 13*w*s^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) nw) (pow_ne_zero _ ns)
  have sol := (((y.sub v).sub u).sub const).div den nz
  refine ⟨(((0-f^4*(3840*a^2*s*x^4))-u₀^2*f^2*(48*a^2*s*x^2))-
    u₀^4*(-s^3*(c-5*s+5*w^2)))/(13*w*s^2),?_,?_⟩
  · convert sol using 1
    apply (eq_div_iff (den.nonzero nz)).mpr
    ring
  · field_simp
    ring

end QSR.Integration.Ord.AxisField.Lower
