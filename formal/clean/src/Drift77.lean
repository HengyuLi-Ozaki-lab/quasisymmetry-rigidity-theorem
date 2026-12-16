import Limit75
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem drift77 (co : ConstantsIn O) (g : Tangent69 h O η)
    {s p q b a : ResidueField O}
    (hs : Reduces O (S74 h) s) (ds : Reduces O (η*δ (S74 h)) p)
    (hp : Reduces O (η*δ (δ (W h))) p)
    (hq : Reduces O (η^2*δ (δ (δ (W h)))) q)
    (hx : Reduces O (η*X h) 0) (hb : Reduces O (η/(k h)⁻¹^2) b)
    (ha : Reduces O (realInclusion m.a) a) (eq : b^2*s^4+a^2*p^2=0) :
    4*b^2*s^3*p+2*a^2*p*q=0 := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mk := l (first_coords h).1
  have mw := l (first_coords h).2.1
  have mp := intrinsic_stable h _ (intrinsic_stable h _ mw)
  have tk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [inv_pow,div_inv_eq_mul] at hb
  have B : Rate73 h O η 1 b 0 := by
    refine ⟨_,pow_mem mk 2,by rw [pow_one];exact hb,?_⟩
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have t := (two.mul hb).mul hx
    rw [mul_zero] at t
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    simp only [show 2-1=1 from rfl,pow_one,Nat.cast_ofNat]
    convert t using 1
    unfold X
    field_simp
    ring
  have S : Rate73 h O η 0 s p :=
    ⟨_,(mem74 h).1,by rw [pow_zero,one_mul];exact hs,by rw [pow_one];exact ds⟩
  have P : Rate73 h O η 1 p q :=
    ⟨_,mp,by rw [pow_one];exact hp,hq⟩
  have A : Rate73 h O η 0 a 0 :=
    ⟨_,(intrinsic h).algebraMap_mem (m.a:ℂ),by rw [pow_zero,one_mul];exact ha,
      by rw [Derivation.map_algebraMap,mul_zero];exact Reduces.zero O⟩
  have y := (B.sq.mul S.fourth).add (A.sq.mul P.sq)
  rw [eq] at y
  have t := y.next g (show (0:K) ∈ intrinsic h from zero_mem _)
    (by rw [mul_zero];exact Reduces.zero O)
  rw [map_zero,mul_zero] at t
  have u := t.unique (Reduces.zero O)
  linear_combination u

theorem elim77 {F : Type} [Field F] [CharZero F]
    {s p q r b a : F} (na : a ≠ 0) (np : p ≠ 0)
    (e₁ : 2*(s*q+p^2)=0) (e₂ : 2*(s*r+3*p*q)=0)
    (e₃ : 32*b^2*s^2*p^2 + 8*a^2*(p*r+q^2)=0)
    (dr : b^2*s^4+a^2*p^2=0 → 4*b^2*s^3*p+2*a^2*p*q=0) : False := by
  have h : b^2*s^4+a^2*p^2=0 := by
    apply mul_right_injective₀ (mul_ne_zero (by norm_num : (32:F) ≠ 0) (pow_ne_zero 2 np))
    linear_combination s^2*e₃ - 4*a^2*(s*p*e₂+(s*q-4*p^2)*e₁)
  have d := dr h
  apply mul_ne_zero (mul_ne_zero (by norm_num : (6:F) ≠ 0) (pow_ne_zero 2 na)) (pow_ne_zero 3 np)
  linear_combination 4*p*h+a^2*p*e₁-s*d

end QSR.Integration.Ord.AxisField.Lower
