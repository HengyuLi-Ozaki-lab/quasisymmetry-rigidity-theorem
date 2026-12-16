import ReadAX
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


variable {z T W R L J x a d r : K}
  {l ξ z₂ t₂ w₂ r₂ l₂ : ResidueField O}

def Velocity (O : ValuationSubring K) (η z T W R L x a d r : K)
    (zz tt ww rr ll : ResidueField O) : Prop :=
    Reduces O ((η*δ z-z*(2-z)-η*a)/η^2) zz ∧
    Reduces O ((η*δ T-4*T-η*(-x*T))/η^2) tt ∧
    Reduces O ((η*δ W-η*d)/η^2) ww ∧
    Reduces O ((η*δ R-((z-2)*R-mu z T W L/(4*z^2))-η*moveR z R a r)/η^2) rr ∧
    Reduces O ((η*δ L- -8*L-η*(2*x*L))/η^2) ll

theorem transport (co : ConstantsIn O)
    (hz : Reduces O z n) (ht : Reduces O T t) (hw : Reduces O W w) (hR : Reduces O R ξ)
    (hl : Reduces O L l) (nn : n≠0) (dj : δ J=0)
    (rates : Velocity O η z T W R L x a d r z₂ t₂ w₂ r₂ l₂) :
    Reduces O ((η*δ (mu z T W L)-(dm z T W L-2*mu z T W L)-η*dMu z T W L x a d)/η^2)
      (gradM n t w l z₂ t₂ w₂ l₂) ∧
    Reduces O ((η*δ (leadX z T W R L J)-(leadY z T W R L J-2*leadX z T W R L J)
      -η*slopeX z T W R a (-x*T) d (moveR z R a r) (2*x*L))/η^2)
      (slopeX n t w ξ z₂ t₂ w₂ r₂ l₂) ∧
    Reduces O ((η*δ (leadY z T W R L J-4*leadX z T W R L J)- -6*T
      -η*dGap z T W (4*z^2*R) L x a d r)/η^2)
      (gradG n t w ξ z₂ t₂ w₂ r₂ l₂) := by
  obtain ⟨rz,rt,rw',rr,rl⟩ := rates
  have nz := hz.nonzero nn
  obtain ⟨eM,eX,eG⟩ := along η z T W R L J dj
  obtain ⟨sM,sX,sG⟩ := static z T W R L J nz
  obtain ⟨dM,dG⟩ := dynamic z T W R L x a d r nz
  refine ⟨?_,?_,?_⟩
  · rw [eM,←sM,←dM]
    convert read_gradM hz ht hw hl rz rt rw' rl using 1
    unfold gradM
    ring
  · rw [eX,←sX]
    convert read_slopeX co nn hz ht hw hR rz rt rw' rr rl using 1
    unfold slopeX
    ring
  · rw [eG,←sG,←dG]
    convert read_gradG co nn hz ht hw hR rz rt rw' rr rl using 1
    unfold gradG
    ring

theorem corrected {aa zz ww U : ResidueField O} (co : ConstantsIn O)
    (hz : Reduces O z n) (ht : Reduces O T t) (hw : Reduces O W w) (hR : Reduces O R ξ)
    (hl : Reduces O L l) (nn : n≠0) (dj : δ J=0)
    (rates : Velocity O η z T W R L x a d r zz (-aa*t) ww (moveR n ξ zz U) (2*aa*l)) :
    Reduces O ((η*δ (mu z T W L)-(dm z T W L-2*mu z T W L)-η*dMu z T W L x a d)/η^2)
      (dMu n t w l aa zz ww) ∧
    Reduces O ((η*δ (leadX z T W R L J)-(leadY z T W R L J-2*leadX z T W R L J)
      -η*slopeX z T W R a (-x*T) d (moveR z R a r) (2*x*L))/η^2)
      (slopeX n t w ξ zz (-aa*t) ww (moveR n ξ zz U) (2*aa*l)) ∧
    Reduces O ((η*δ (leadY z T W R L J-4*leadX z T W R L J)- -6*T
      -η*dGap z T W (4*z^2*R) L x a d r)/η^2)
      (dGap n t w (4*n^2*ξ) l aa zz ww U) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨dm',dg'⟩ := dynamic n t w ξ l aa zz ww U nn
  rw [←dm',←dg']
  exact transport co hz ht hw hR hl nn dj rates

end QSR.Integration.Ord.AxisField.Lower.DiffAX
