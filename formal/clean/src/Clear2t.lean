import Field2s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 32000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e w d : ResidueField O} {s : ℂ}


noncomputable def weighted2t (e U G z a T nr nd nh nf qr qd qh c3 c4 c5 : K) : K :=
  U^2*G*z^3*(256*nf-144*qr*nr-72*qd*nd-qh*nh)
    - 128*(T^5*a^3)*(e^3*c3+e^4*c4+e^5*c5)

theorem clear2t {e U G z a T nr nd nh nf H qr qd qh c3 c4 c5 : K}
    (ne : e ≠ 0) (tiny : Reduces O e 0)
    (nz : 128*(T^5*a^3) ≠ 0)
    (unit : (128*(T^5*a^3))⁻¹ ∈ O)
    (rows : nr = 0 ∧ nd = 0 ∧ nh = 0 ∧ nf = T^5*a^3*e^9*H)
    (eq : ∃ y ∈ O, weighted2t e U G z a T nr nd nh nf qr qd qh c3 c4 c5 = e^6*y) :
    Tiny134 O (e^5)
      (e^3 * (G*z^3*(e^2*(2*U^2*(e^4*H)))) - e^3*c3 - e^4*c4 - e^5*c5) := by
  obtain ⟨y,my,hy⟩ := eq
  have t : Tiny134 O (e^5)
      (weighted2t e U G z a T nr nd nh nf qr qd qh c3 c4 c5) := by
    unfold Tiny134
    rw [hy, show e^6*y=e^5*(e*y) by ring,mul_div_cancel_left₀ _ (pow_ne_zero 5 ne)]
    simpa only [zero_mul] using tiny.mul (Reduces.self (⟨y,my⟩ : O))
  have h := t.mul unit
  convert h using 1
  obtain ⟨hr,hd,hh,hf⟩ := rows
  rw [←inv_mul_cancel_left₀ nz (e^3 * (G*z^3*(e^2*(2*U^2*(e^4*H)))) - e^3*c3 - e^4*c4 - e^5*c5)]
  congr 1
  unfold weighted2t
  rw [hr,hd,hh,hf]
  ring

theorem unit2t (co : ConstantsIn O) (na : m.a ≠ 0) {T : K} (nt : T ≠ 0) (it : T⁻¹ ∈ O) :
    128*(T^5*(realInclusion m.a)^3) ≠ 0 ∧
      (128*(T^5*(realInclusion m.a)^3))⁻¹ ∈ O := by
  have nz : realInclusion m.a ≠ 0 :=
    (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr na)
  have ia : (realInclusion m.a)⁻¹ ∈ O := by
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O
    rw [←map_inv₀]
    exact co _
  have inum : (128:K)⁻¹ ∈ O := by
    simpa only [map_inv₀,map_ofNat] using co ((128:ℂ)⁻¹)
  refine ⟨mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 5 nt) (pow_ne_zero 3 nz)),?_⟩
  rw [mul_inv,mul_inv,←inv_pow,←inv_pow]
  exact O.toSubring.mul_mem inum (O.toSubring.mul_mem (O.toSubring.pow_mem it 5) (O.toSubring.pow_mem ia 3))

end QSR.Integration.Ord.AxisField.Lower
