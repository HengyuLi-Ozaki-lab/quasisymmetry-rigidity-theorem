import TransportAX
import QuotientAX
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


variable {z P E R T W L A x r S Z : K}
  {ξ l u aa X ww U σ Zr a : ResidueField O}

theorem directions (co : ConstantsIn O) (ne : η≠0) (nn : n≠0)
    (hz : Reduces O z n) (ht : Reduces O T t) (hR : Reduces O R ξ) (hl : Reduces O L l)
    (de : δ η= -P) (dE : η*δ E=(2-z)*E)
    (dt : η*δ T=(2-P)*T) (dl : η*δ L=2*(P-2)*L)
    (e : R=(E-4*z)/(4*z^2)/η)
    (hp : Reduces O ((P+2)/η) X)
    (hα : Reduces O ((P+2-η*x)/η^2) aa)
    (hr : Reduces O ((eqM2g P z E (η*δ z)/η-mu z T W L)/η) u)
    (hu : Reduces O ((eqM2g P z E (η*δ z)/η-mu z T W L-η*r)/η^2) U)
    (hW : Reduces O ((δ W-corrW T W L A)/η) ww) :
    let zz := u/4+n^2*ξ*X
    Velocity O η z T W R L x (corrZ z T W R L) (corrW T W L A) r
      zz (-aa*t) ww (moveR n ξ zz U) (2*aa*l) := by
  intro zz
  letI : CharZero (ResidueField O) := co.characteristic
  have nz := hz.nonzero nn
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have hz₂ : Reduces O ((η*δ z-z*(2-z)-η*corrZ z T W R L)/η^2) zz := by
    rw [point_z (P:=P) ne nz e]
    exact (hr.div four (by norm_num)).add (((hz.pow 2).mul hR).mul hp)
  refine ⟨hz₂,?_,?_,?_,?_⟩
  · rw [dt]
    convert hα.neg.mul ht using 1
    ring
  · rw [←mul_sub,sq,←div_div,mul_div_cancel_left₀ _ ne]
    exact hW
  · rw [rapid ne nz de dE e]
    exact moveR_read co nn hz hR hz₂ hu
  · rw [dl]
    convert (two.mul hα).mul hl using 1
    ring

theorem ww_of_wave (co : ConstantsIn O) (nn : n≠0) (nt : t≠0)
    (hT : Reduces O T t) (ez : σ*t=4*n*Zr)
    (h : Wave O η (δ W) (S/T-W^2-A) (σ/t-w^2-a) ((Zr-σ*w)/t)) :
    Reduces O ((δ W-corrW T W (S/T^2) A)/η) (σ/(4*n)-σ*w/t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hq : S/T^2*T=S/T := by rw [sq,←div_div,div_mul_cancel₀ _ (hT.nonzero nt)]
  have hn : 4*n≠0 := mul_ne_zero (by norm_num) nn
  have hr : σ/(4*n)=Zr/t := by
    rw [div_eq_div_iff hn nt]
    linear_combination ez
  unfold corrW
  rw [hq,hr,←sub_div]
  exact h.slope

end QSR.Integration.Ord.AxisField.Lower.DiffAX
