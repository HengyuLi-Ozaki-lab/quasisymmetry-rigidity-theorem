import ModelAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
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
open TestAL RawAP


variable {z T W L J ζ x P E r a : K}
variable {F : Type} [_root_.Field F]

theorem lead_gap [CharZero F] (z t w ξ L J : F) (nz : z≠0) :
    gap z t w (4*z^2*ξ) L J = leadY z t w ξ L J-4*leadX z t w ξ L J := by
  unfold gap leadY leadX ax ay
  simp only [div_eq_mul_inv,mul_inv,←inv_pow]
  linear_combination 12*z*ξ*(mul_inv_cancel₀ nz)

theorem dzeta (ne : η≠0) (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (d : ζ=(E-4*z)/η)
    (em : eqM2g P z E (η*δ z)/η=mu z T W L+η*r) :
    η*δ ζ=(2-z)*ζ-mu z T W L-η*r := by
  have eq : η*δ (E-4*z)=(2-z)*(E-4*z+4*z)-4*(η*δ z) := by
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral]
    linear_combination dE
  rw [d,TestAL.motion ne de (sub_add_cancel E (4*z)) eq,em]
  ring

theorem slopeM (ne : η≠0) (hz : η*δ z=z*(2-z)+η*a)
    (dt : η*δ T=(2-P)*T) (dl : η*δ L=2*(P-2)*L) (ex : P= -2+η*x) :
    η*δ (mu z T W L)=dm z T W L-2*mu z T W L+η*dMu z T W L x a (δ W) := by
  subst P
  unfold dm mu dMu
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_sub,map_neg,Fast.derivative_numeral δ 128,Fast.derivative_numeral δ 6,Fast.derivative_numeral δ 10,Fast.derivative_numeral δ 20]
  linear_combination (-128*L-T+10*W)*hz-(z+6)*dt-128*z*dl

theorem slopeGap (ne : η≠0) (nz : z≠0) (hz : η*δ z=z*(2-z)+η*a)
    (dt : η*δ T=(2-P)*T) (dl : η*δ L=2*(P-2)*L) (ex : P= -2+η*x)
    (dj : δ J=0) (ds : η*δ ζ=(2-z)*ζ-mu z T W L-η*r) :
    η*δ (gap z T W ζ L J)= -6*T+η*dGap z T W ζ L x a (δ W) r := by
  subst P
  unfold gap dGap
  simp only [div_eq_mul_inv,← inv_pow, sq (z⁻¹),Derivation.leibniz_inv,
    Derivation.leibniz,smul_eq_mul,map_add,map_sub,map_neg,dj,
    Fast.derivative_numeral δ 4,Fast.derivative_numeral δ 48,Fast.derivative_numeral δ 13,
    Fast.derivative_numeral δ 5,Fast.derivative_numeral δ 30,Fast.derivative_numeral δ 3]
  unfold mu at ds
  linear_combination
    (-1-5*z⁻¹-4*(z⁻¹)^2)*dt+48*dl+3*z⁻¹*ds+
    (-(-5*T+30*W+3*ζ)*(z⁻¹)^2+8*T*(z⁻¹)^3)*hz+
    (384*L+3*ζ*z⁻¹*z-6*ζ*z⁻¹-8*(z⁻¹)^2*z*T+16*(z⁻¹)^2*T
       -5*z⁻¹*z*T+30*z⁻¹*z*W+2*z⁻¹*T-60*z⁻¹*W-2*T)*(mul_inv_cancel₀ nz)

theorem diffM (ne : η≠0) (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (em : eqM2g P z E (η*δ z)/η=mu z T W L+η*r)
    (dm1 : η*δ (mu z T W L)=dm z T W L-2*mu z T W L+η*dMu z T W L x a (δ W))
    (ex : P= -2+η*x) :
    md P z E (η*δ P) (η*δ z) (η*δ (η*δ z))/η =
      dm z T W L+η*(dMu z T W L x a (δ W)-x*mu z T W L+η*δ r-2*P*r) := by
  have eq := (div_eq_iff ne).mp em
  rw [← Force2aa.derivative η P z E dE,mul_div_cancel_left₀ _ ne,eq]
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,de,ex]
  linear_combination dm1

theorem moveGap {y U : K} (ne : η≠0) (de : δ η= -P)
    (ex : P= -2+η*x) (ey : η*δ P=η*y) (es : y-4*x=gap z T W ζ L J+η*U)
    (ds : η*δ (gap z T W ζ L J)= -6*T+η*dGap z T W ζ L x a (δ W) r) :
    η*δ (η*δ P)/η =
      -6*T + 4*y - P*(gap z T W ζ L J) + η*(η*δ U-2*P*U+dGap z T W ζ L x a (δ W) r) := by
  have dX : η*δ x=y+P*x := by
    have hp := congrArg δ ex
    rw [map_add,map_neg,Fast.derivative_numeral,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,de] at hp
    have dp : δ P=y := mul_left_cancel₀ ne ey
    rw [dp] at hp
    linear_combination -hp
  have e := congrArg δ es
  rw [map_sub,map_add,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Fast.derivative_numeral,de] at e
  rw [ey,mul_div_cancel_left₀ _ ne,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de]
  linear_combination η*e+4*dX+ds-P*es

end QSR.Integration.Ord.AxisField.Lower.JointAR
