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


variable {F : Type} [_root_.Field F]

noncomputable def gradM (z T W L dz dt dw dl : F) :=
  -128*(dl*z+L*dz)-dt*(z+6)-T*dz+dw*(10*z-20)+10*W*dz

noncomputable def gradG (z T W R dz dt dw dr dl : F) :=
  48*dl-dt-13*dw+(-5*dt+30*dw)/z-(-5*T+30*W)*dz/z^2-4*dt/z^2+8*T*dz/z^3+12*(dz*R+z*dr)

theorem along (η z T W R L J : K) (dj : δ J=0) :
    η*δ (mu z T W L) =
      gradM z T W L (η*δ z) (η*δ T) (η*δ W) (η*δ L) ∧
    η*δ (leadX z T W R L J) =
      slopeX z T W R (η*δ z) (η*δ T) (η*δ W) (η*δ R) (η*δ L) ∧
    η*δ (leadY z T W R L J-4*leadX z T W R L J) =
      gradG z T W R (η*δ z) (η*δ T) (η*δ W) (η*δ R) (η*δ L) := by
  refine ⟨?_,?_,?_⟩
  · unfold gradM mu
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_sub,map_neg,
      Fast.derivative_numeral δ 128,Fast.derivative_numeral δ 6,
      Fast.derivative_numeral δ 10,Fast.derivative_numeral δ 20]
    ring
  · unfold slopeX leadX ax
    simp only [div_eq_mul_inv,← inv_pow,sq (z⁻¹),Derivation.leibniz_inv,
      Derivation.leibniz,smul_eq_mul,map_add,map_sub,map_neg,dj,
      Fast.derivative_numeral δ 2,Fast.derivative_numeral δ 3,Fast.derivative_numeral δ 4,
      Fast.derivative_numeral δ 6,Fast.derivative_numeral δ 48,
      Fast.derivative_numeral δ 13,Fast.derivative_numeral δ 30]
    ring
  · unfold gradG leadY leadX ax ay
    simp only [div_eq_mul_inv,← inv_pow,sq (z⁻¹),Derivation.leibniz_inv,
      Derivation.leibniz,smul_eq_mul,map_add,map_sub,map_neg,dj,
      Fast.derivative_numeral δ 2,Fast.derivative_numeral δ 3,Fast.derivative_numeral δ 4,
      Fast.derivative_numeral δ 6,Fast.derivative_numeral δ 12,Fast.derivative_numeral δ 48,
      Fast.derivative_numeral δ 13,Fast.derivative_numeral δ 30]
    ring

variable [CharZero F]

theorem static (z T W R L J : F) (nz : z≠0) :
    gradM z T W L (z*(2-z)) (4*T) 0 (-8*L) = dm z T W L-2*mu z T W L ∧
    slopeX z T W R (z*(2-z)) (4*T) 0 ((z-2)*R-mu z T W L/(4*z^2)) (-8*L) =
      leadY z T W R L J-2*leadX z T W R L J ∧
    gradG z T W R (z*(2-z)) (4*T) 0 ((z-2)*R-mu z T W L/(4*z^2)) (-8*L) =
      -6*T := by
  refine ⟨?_,?_,?_⟩
  · unfold gradM dm mu
    ring
  · unfold slopeX leadY leadX mu ay ax
    simp only [div_eq_mul_inv,mul_inv,←inv_pow]
    linear_combination (-192*L*(z⁻¹)*z - 192*L + 4*(z⁻¹)^2*T*z - 8*(z⁻¹)^2*T - 8*(z⁻¹)*T)*(mul_inv_cancel₀ nz)
  · unfold gradG mu
    simp only [div_eq_mul_inv,mul_inv,←inv_pow]
    linear_combination (384*L*(z⁻¹)*z + 384*L - 8*(z⁻¹)^2*T*z + 16*(z⁻¹)^2*T - 2*(z⁻¹)*T*z + 20*(z⁻¹)*T - 2*T)*(mul_inv_cancel₀ nz)

theorem dynamic (z T W R L x a d r : F) (nz : z≠0) :
    gradM z T W L a (-x*T) d (2*x*L) = dMu z T W L x a d ∧
    gradG z T W R a (-x*T) d (moveR z R a r) (2*x*L) = dGap z T W (4*z^2*R) L x a d r := by
  constructor
  · unfold gradM dMu
    ring
  · unfold gradG dGap moveR
    simp only [div_eq_mul_inv,mul_inv,←inv_pow]
    linear_combination (12*(z⁻¹)*R*a*z - 3*(z⁻¹)*r - 12*R*a)*(mul_inv_cancel₀ nz)

end QSR.Integration.Ord.AxisField.Lower.DiffAX
