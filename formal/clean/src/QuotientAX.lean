import DefsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.DiffAX
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV


variable {z P E R T W L a r : K}

theorem rapid (ne : η≠0) (nz : z≠0) (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (e : R=(E-4*z)/(4*z^2)/η) :
    (η*δ R-((z-2)*R-mu z T W L/(4*z^2))-η*moveR z R a r)/η^2 =
      moveR z R ((η*δ z-z*(2-z)-η*a)/η^2) ((eqM2g P z E (η*δ z)/η-mu z T W L-η*r)/η^2) := by
  have n4 : 4*z^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have eζ : 4*z^2*R=(E-4*z)/η := by
    rw [e,←mul_div_assoc,mul_div_cancel₀ _ n4]
  have dζ : η*δ (4*z^2*R)=(2-z)*(4*z^2*R)-eqM2g P z E (η*δ z)/η := by
    rw [eζ]
    apply TestAL.motion ne de (sub_add_cancel E (4*z))
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral]
    linear_combination dE
  have ev : η*δ (4*z^2*R)=8*z*(η*δ z)*R+4*z^2*(η*δ R) := by
    simp only [sq,Derivation.leibniz,smul_eq_mul,Fast.derivative_numeral δ 4]
    ring
  rw [ev] at dζ
  have aux : η*δ R=(z-2)*R+moveR z R (η*δ z-z*(2-z)) (eqM2g P z E (η*δ z)/η) := by
    apply mul_left_cancel₀ n4
    unfold moveR
    rw [mul_add,mul_sub,mul_div_cancel₀ _ n4,←mul_div_assoc,
      show 4*z^2*(-2*R*(η*δ z-z*(2-z)))=z*(4*z*(-2*R*(η*δ z-z*(2-z)))) by ring,
      mul_div_cancel_left₀ _ nz]
    linear_combination dζ
  rw [aux]
  unfold moveR
  ring

theorem moveR_read {ξ d u : ResidueField O}
    (co : ConstantsIn O) (nn : n≠0) (hz : Reduces O z n) (hr : Reduces O R ξ)
    (ha : Reduces O a d) (hu : Reduces O r u) :
    Reduces O (moveR z R a r) (moveR n ξ d u) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa using num O 4
  have two : Reduces O 2 2 := by simpa using num O 2
  exact (((two.neg.mul hr).mul ha).div hz nn).sub
    (hu.div (four.mul (hz.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ nn)))

theorem point_z (ne : η≠0) (nz : z≠0) (e : R=(E-4*z)/(4*z^2)/η) :
    (η*δ z-z*(2-z)-η*corrZ z T W R L)/η^2 =
    (eqM2g P z E (η*δ z)/η-mu z T W L)/η/4+z^2*R*((P+2)/η) := by
  have n4 : 4*z^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have eζ : 4*z^2*R=(E-4*z)/η := by
    rw [e,←mul_div_assoc,mul_div_cancel₀ _ n4]
  have hx : E=4*z+η*(4*z^2*R) := by rw [eζ,mul_div_cancel₀ _ ne];ring
  unfold eqM2g corrZ
  rw [hx]
  field_simp <;> ring_nf <;> field_simp <;> ring

end QSR.Integration.Ord.AxisField.Lower.DiffAX
