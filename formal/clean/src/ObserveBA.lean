import DriftBA
import ModelBA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionBA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV ChainAW DiffAX

variable {z T W L J H A C D R x y P₀ E u₀ v₀ : K}
variable {X₁ Y₁ u₁ v₁ q₃ rQ a₁ b₁ x₂ g₂ : ResidueField O}

theorem at_center {u₀ x x₀ : K} (tiny : Reduces O η 0)
    (rx : Reduces O x X₁) (ru : Reduces O u₀ u₁) (eu : x=x₀+η*u₀) : Reduces O x₀ X₁ := by
  have eq := rx.sub (tiny.mul ru)
  rw [eu, add_sub_cancel_right, zero_mul, sub_zero] at eq
  exact eq

theorem observe (co : ConstantsIn O) (ne : η≠0) (nz : z≠0) (nt : T≠0)
    (tiny : Reduces O η 0) (de : δ η= -P₀) (he : E=4*z+4*z^2*(η*R))
    (ex : P₀= -2+η*x) (ey : η*δ P₀=η*y)
    (eu : x=leadX z T W R L J+η*u₀) (ev : y=leadY z T W R L J+η*v₀)
    (rx : Reduces O x X₁) (ry : Reduces O y Y₁)
    (ru : Reduces O u₀ u₁) (rv : Reduces O v₀ (v₁+4*u₁))
    (dx₂ : Reduces O ((η*δ (leadX z T W R L J)-(leadY z T W R L J-2*leadX z T W R L J)
      -η*dx z T W R L J H A C D)/η^2) x₂)
    (dg₂ : Reduces O ((η*δ (leadY z T W R L J-4*leadX z T W R L J)- -6*T
      -η*dGap z T W (4*z^2*R) L (leadX z T W R L J) (corrZ z T W R L)
        (corrW T W L A) (resP z T W R L J H A C D))/η^2) g₂)
    (ra : Reduces O ((η*δ (alpha z T W R L J H A C D)
      -(beta z T W R L J H A C D+(leadX z T W R L J)^2-dx z T W R L J H A C D
        -(z-2)*force z T W R L))/η) a₁)
    (rb : Reduces O ((η*δ (beta z T W R L J H A C D)-dotBeta z T W R L J H A C D)/η) b₁)
    (rq : Reduces O ((eqQ2g P₀ z E (η*δ P₀) (η*δ (η*δ P₀))/η-qu z T
      -η*obsQ z T W R L J H A C D)/η^2) q₃)
    (rr : Reduces O ((QR η z R x y-QR 0 z R (leadX z T W R L J) (leadY z T W R L J))/η) rQ) :
    let U₀ := u₀-alpha z T W R L J H A C D
    let Z₀ := v₀-4*u₀-beta z T W R L J H A C D
    let K₁ := force z T W R L
    Reduces O ((η*δ U₀-Z₀-(z-2)*K₁)/η) (3*X₁*u₁-x₂-a₁) ∧
    Reduces O ((η*δ Z₀+2*z*U₀+(z+2)*Z₀-4*K₁)/η)
      (q₃/4+2*X₁*v₁-g₂+u₁*(Y₁-4*X₁)-rQ/4-b₁) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have nf : (4 : ResidueField O) ≠ 0 := by norm_num
  have rx₀ := at_center tiny rx ru eu
  have ry₀ := at_center tiny ry rv ev
  constructor
  · rw [driftU (d₁:=dx z T W R L J H A C D) ne de ex ey eu ev]
    have sx := (two.mul rx).add rx₀
    rw [show 2*X₁+X₁=3*X₁ by ring] at sx
    exact ((sx.mul ru).sub dx₂).sub ra
  · let g₁ := dGap z T W (4*z^2*R) L (leadX z T W R L J) (corrZ z T W R L)
        (corrW T W L A) (resP z T W R L J H A C D)
    have e := driftGap (T:=T) (g₁:=g₁) ne de ex ey eu ev
    have cut := cutQ (z:=z) (e:=η) (ξ:=R) (T:=T) nz ne eu ev e
    have zq := driftZ ne eu cut (formQ z T W R L J H A C D nz nt)
    rw [zq]
    have rv' := rv.sub (four.mul ru)
    rw [add_sub_cancel_right] at rv'
    have rq' : Reduces O ((eqQ2g (-2+η*x) z (4*z+4*z^2*(η*R)) (η*y) (η*δ (η*δ P₀))/η
        -qu z T-η*obsQ z T W R L J H A C D)/η^2) q₃ := by
      rw [←ey,←ex,←he]
      exact rq
    exact (((((rq'.div four nf).add ((two.mul rx).mul rv')).sub dg₂).add
      (ru.mul (ry₀.sub (four.mul rx₀)))).sub (rr.div four nf)).sub rb

end QSR.Integration.Ord.AxisField.Lower.MotionBA
