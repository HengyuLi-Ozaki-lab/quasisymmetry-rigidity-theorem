import DefsBD
import ModelBAR
import SplitAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ExtraBD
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



variable {F : Type} [_root_.Field F] [CharZero F]
variable {e z u v r s a d x y q T W R L J H A C D : F}

theorem extract (ne : e≠0)
    (eq : (u-v)/e=Bx z*a+By z*d+r)
    (model : Bx z*x+By z*(y+4*x)+s=q) :
    balance e z (a-x) (d-4*a-y) = ((u-v-e*q)/e^2-(r-s)/e)/16 := by
  rw [show (u-v-e*q)/e^2=((u-v)/e-q)/e by rw [sq,←div_div,sub_div,mul_div_cancel_left₀ _ ne]]
  rw [eq,←model,←sub_div,div_div]
  unfold balance
  congr 1 <;> ring

theorem link (ne : e≠0) (nz : z≠0) (nt : T≠0)
    (he : r=4*z+4*z^2*(e*R)) (ex : u= -2+e*x) (ey : v=e*y) :
    let x₀ := leadX z T W R L J
    let y₀ := leadY z T W R L J
    let U := (x-x₀)/e-alpha z T W R L J H A C D
    let Z := (y-y₀)/e-4*((x-x₀)/e)-beta z T W R L J H A C D
    balance e z U Z =
      ((eqB2g u z r v/e-bu z T W L J-e*obsB z T W R L J H A C D)/e^2-
        (BR e z R x y-BR 0 z R x₀ y₀)/e)/16 := by
  intro x₀ y₀ U Z
  have ea : x=x₀+e*((x-x₀)/e) := by rw [mul_div_cancel₀ _ ne]; ring
  have ed : y=y₀+e*((y-y₀)/e) := by rw [mul_div_cancel₀ _ ne]; ring
  rw [he,ex,ey]
  exact extract ne (cutB (z:=z) (T:=T) (e:=e) (ξ:=R) nz ne ea ed)
    (modelB z T W R L J H A C D nz nt)

theorem balance_eq (ne : e≠0) :
    Bx z*u+By z*(v+4*u)=16*e*balance e z u v := by
  unfold balance
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ne)]

end QSR.Integration.Ord.AxisField.Lower.ExtraBD
