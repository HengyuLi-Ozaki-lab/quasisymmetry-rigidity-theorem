import ModelBAR
import ModelCAR
import ModelQAR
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


variable {F : Type} [_root_.Field F] [CharZero F]
variable {z T W L J H ξ x y e u₀ v₀ : F}

theorem firstB (nz : z≠0) :
    Bx z*leadX z T W ξ L J+By z*leadY z T W ξ L J+Bz z ξ=bu z T W L J := by
  unfold Bx By Bz leadX leadY ax ay bu
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,Nat.cast_zero]
  linear_combination (-96*z⁻¹*T-8*z*T-120*T+720*W)*(mul_inv_cancel₀ nz)

theorem firstC (nz : z≠0) :
    Cx z*leadX z T W ξ L J+Cy z*leadY z T W ξ L J+Cz z ξ T W L J H=0 := by
  unfold Cx Cy Cz leadX leadY ax ay
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,Nat.cast_zero]
  linear_combination (-18432*z⁻¹*z*T-2048*z^2*T-23040*z*T+138240*z*W)*(mul_inv_cancel₀ nz)

theorem firstQ (nz : z≠0) :
    let a := leadX z T W ξ L J
    let b := leadY z T W ξ L J
    4*(-6*T+4*b+2*(b-4*a))+Qx z*a+Qy z*b+Qz z ξ=qu z T := by
  dsimp only [Qx,Qy,Qz,leadX,leadY,ax,ay,qu]
  simp only [div_eq_mul_inv,mul_inv,←inv_pow,Nat.cast_zero]
  linear_combination (-8*T)*(mul_inv_cancel₀ nz)

theorem cutB (nz : z≠0) (ne : e≠0)
    (a : x=leadX z T W ξ L J+e*u₀) (b : y=leadY z T W ξ L J+e*v₀) :
    (eqB2g (-2+e*x) z (4*z+4*z^2*(e*ξ)) (e*y)/e-bu z T W L J)/e =
      Bx z*u₀+By z*v₀+BR e z ξ x y := by
  rw [B_exact,←firstB (ξ:=ξ) nz,a,b]
  field_simp
  <;> ring

theorem cutC (nz : z≠0) (ne : e≠0)
    (a : x=leadX z T W ξ L J+e*u₀) (b : y=leadY z T W ξ L J+e*v₀) :
    comb (e*x) (e*y) z (e*ξ) T W L J H e/e^2 =
      Cx z*u₀+Cy z*v₀+CR e z ξ x y T W L J H := by
  have k := firstC (T:=T) (W:=W) (L:=L) (ξ:=ξ) (J:=J) (H:=H) nz
  rw [C_exact,a,b,div_eq_iff (pow_ne_zero _ ne)]
  linear_combination e*k

theorem cutQ {V D R : F} (nz : z≠0) (ne : e≠0)
    (a : x=leadX z T W ξ L J+e*u₀) (b : y=leadY z T W ξ L J+e*v₀)
    (da : V/e= -6*T+4*y-(-2+e*x)*(leadY z T W ξ L J-4*leadX z T W ξ L J)
      +e*(D-2*(-2+e*x)*(v₀-4*u₀)+R)) :
    (eqQ2g (-2+e*x) z (4*z+4*z^2*(e*ξ)) (e*y) V/e-qu z T)/e =
      4*(D-2*(-2+e*x)*(v₀-4*u₀)+R-x*(leadY z T W ξ L J-4*leadX z T W ξ L J))
      +16*v₀+Qx z*u₀+Qy z*v₀+QR e z ξ x y := by
  have k := firstQ (T:=T) (W:=W) (L:=L) (ξ:=ξ) (J:=J) nz
  dsimp only at k
  rw [Q_exact,div_eq_iff ne,sub_eq_iff_eq_add,div_eq_iff ne]
  rw [div_eq_iff ne] at da
  linear_combination 4*da+e*k+e*Qx z*a+e*(Qy z+16)*b

end QSR.Integration.Ord.AxisField.Lower.JointAR
