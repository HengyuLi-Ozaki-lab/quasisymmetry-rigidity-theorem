import SolveBB
import OrderPBB
import OrderHBB
import OrderGBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}


theorem cut8 {η ν E : K} (iv : ν/R∈O) (nv : ν≠0)
    (we : E^2/R∈O) (se : Reduces O E 0) (link : ν*E=η) :
    Tiny134 O (ν*R^4) (η^4) := by
  have e := se.pow 2
  rw [zero_pow (by decide : 2≠0)] at e
  have t := smulW1f e (O.toSubring.mul_mem (O.pow_mem iv 3) we)
  unfold Tiny134
  rw [←link,mul_pow,pow_succ' ν,mul_assoc,mul_div_mul_left _ _ nv]
  rw [div_pow,div_mul_div_comm,←pow_succ,←mul_div_assoc] at t
  convert t using 1
  ring

theorem Physical.octStage (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0) :
    let x := originX h
    let H := shift h s
    let E := originE h s
    let A := originA h s
    ∀ R : K, (∃ ρ, R=ρ^2 ∧ ρ≠0 ∧ Reduces O ρ 0) → R≠0 → Reduces O R 0 → x^2/R∈O → x*E/R∈O → E^2/R∈O → H/R∈O → A/R∈O →
      Stage O R (liftJet h s σ) ∧ DeepMotion h O (X h)⁻¹ (liftJet h s σ) ∧
        OctBounds O R (liftJet h s σ) := by
  have speed := face.speed
  have nt := face.nt
  letI : CharZero (ResidueField O) := co.characteristic
  intro x H E A R square nr sr wx wm we wh wa
  let η := (X h)⁻¹
  let z := z2g h s
  let S := algebraMap ℂ K s
  let T := η*k h^2
  let τ := liftJet h s σ
  let N := centre h s
  have law := a.law
  have motion := a.motion g mz
  have nS : S ≠ 0 := law.ns
  have nT : T ≠ 0 := law.nt
  have nsT := mul_ne_zero nS nT
  have sg : 2*τ 2*τ 0=S := law.ext.sign
  have a9 : τ 9=A/(S*T) := rfl
  have a12 : τ 12=H/4 := by
    change S*T*z⁻¹/4-N=(S*T*z⁻¹-4*N)/4
    ring
  have a13 : τ 13=E/(4*(S*T)) := by
    change z⁻¹/4=(S*T*z⁻¹)/(4*(S*T))
    rw [mul_comm (4:K),mul_div_mul_left _ _ nsT]
  have a14 : τ 14=T := law.ext.temp
  have iv : τ 9/R∈O := by
    have u : (S*T)⁻¹∈O := as_member (((co.specialize s).mul speed).inv (mul_ne_zero hs nt))
    rw [a9,div_right_comm,div_eq_mul_inv _ (S*T)]
    exact O.toSubring.mul_mem wa u
  have nv : τ 9≠0 := by rw [a9];exact div_ne_zero chart.nzA nsT
  have wh' : τ 12/R∈O := by
    rw [a12,div_right_comm,div_eq_mul_inv _ (4:K)]
    exact O.toSubring.mul_mem wh (show (4:K)⁻¹∈O from by simpa only [map_inv₀,map_ofNat] using co ((4:ℂ)⁻¹))
  have wu : τ 13^2/R∈O := by
    have z₁ := ((CubicI.num O 4).mul ((co.specialize s).mul speed)).inv
      (mul_ne_zero (by norm_num) (mul_ne_zero hs nt))
    have zz : (4*(S*T))⁻¹∈O := as_member z₁
    rw [a13,div_pow,div_right_comm,div_eq_mul_inv _ ((4*(S*T))^2),←inv_pow]
    exact O.toSubring.mul_mem we (O.pow_mem zz 2)
  have wx3 : x^3/R∈O := by
    rw [pow_succ,←div_mul_eq_mul_div]
    exact O.toSubring.mul_mem wx (as_member chart.redX)
  have wy : τ 11/R∈O := (project co chart R wa wh wx3 wm).1
  have br : SmallSlots O τ R := ⟨iv,wx,wy,wh',wu⟩
  have r2 : Reduces O (τ 2) (putConstant co (m.a:ℂ)) := by
    change Reduces O (σ 2) _
    rw [a.old.a]
    exact co.specialize _
  have n2 := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rt : Reduces O (τ 14) t := by rw [a14];exact speed
  have st : Stage O R τ := motionStage co g a.old.side (ct:=rfl) motion br
    ⟨_,r2,n2⟩ ⟨_,rt,nt⟩ nv nr sr

  have link : τ 9*E=η := by
    change τ 9*(S*T*z⁻¹)=η
    rw [a9,←mul_assoc,div_mul_cancel₀ _ nsT]
    exact law.az
  have cut := cut8 iv nv we chart.redE link
  have sub : (fun j => (substJet j).eval τ)=σ := law.ext.read nS nT
  have mv : DeepMotion h O η τ := ⟨motion,shearMotion a g mz⟩
  refine ⟨st,mv,?_,?_,?_,shear8 a g nz mz,square⟩
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4P a rows co st0 g (as_member hw) (as_member hu) speed nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4H a rows co st0 g (as_member hw) (as_member hu) speed nt) cut
  · rw [evalMap,sub]
    exact passDen (pow_ne_zero _ g.ne) (order4G a rows co st0 g (as_member hw) (as_member hu) speed nt) cut

end QSR.Integration.Ord.AxisField.Lower.OriginAS
