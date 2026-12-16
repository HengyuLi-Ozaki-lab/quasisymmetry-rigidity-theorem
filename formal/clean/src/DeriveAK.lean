import ActualAK
import AttachAK
import IdentityAK
import RampAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH


theorem ratio4 {x : K} {u : ResidueField O}
    (co : ConstantsIn O) (rx : Reduces O (4*x) (4*u)) : Reduces O x u := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa using num O 4
  have t := rx.div four (by norm_num)
  rwa [mul_div_cancel_left₀ _ (show (4:K)≠0 by norm_num),mul_div_cancel_left₀ _ (show (4:ResidueField O)≠0 by norm_num)] at t

theorem finish {r z x y T W L j : K} {l j₀ i : ResidueField O}
    (co : ConstantsIn O) (g : Tangent69 h O η) (nr : r≠0) (nn : n≠0)
    (sm : Reduces O (η/r) 0) (d : Data h O η r z x y T W L j n t w l j₀ i) :
    Profile O η r z x y T W L j n t w l j₀ i := by
  obtain ⟨ea,eb,ec,eo⟩ := identity g nn d
  obtain ⟨ra,rb,rc,ro⟩ := ramp co g nr nn sm d
  apply attach co g nr nn d
  constructor
  · apply ratio4 co
    rw [←mul_div_assoc,ea,←div_div,mul_div_cancel_left₀ _ g.ne]
    exact ra
  · rw [eb,←div_div,mul_div_cancel_left₀ _ g.ne]
    exact rb
  · apply ratio4 co
    rw [←mul_div_assoc,ec,←div_div,mul_div_cancel_left₀ _ g.ne,mul_zero]
    exact rc
  · rw [eo,←div_div,mul_div_cancel_left₀ _ g.ne]
    exact ro

theorem derive (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (nr : Ratio h s≠0) (sm : Reduces O ((X h)⁻¹/Ratio h s) 0) :
    Derived h O co s r n t w := by
  exact finish co g nr hn sm (actual r rows st g hw hu face dq data pole hp hq hn nr sm)
end QSR.Integration.Ord.AxisField.Lower.MixedAK
