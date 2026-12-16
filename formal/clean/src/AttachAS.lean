import ScaleAS
import MotionAS
import CheckPAS
import CheckHAS
import CheckGAS
import CheckCAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 140000
attribute [local instance] czW1f

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O}

theorem closedTests : Checks := ⟨checkP,checkH,checkG,checkC⟩

noncomputable def StrongFourth (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let x := originX h
  let H := shift h s
  let E := originE h s
  let A := originA h s
  ∀ R : K, R≠0 → Reduces O R 0 → x^2/R∈O → x*E/R∈O → E^2/R∈O → H/R∈O → A/R∈O →
    Tiny134 O (R^2) (corrected x E H (A/algebraMap ℂ K s))

theorem Physical.fourth (a : Physical h s O r σ) (co : ConstantsIn O)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (mz : z2g h s∈intrinsic h) (hs : putConstant co s≠0)
    (speed : Reduces O ((X h)⁻¹*k h^2) t) (nt : t≠0) :
    StrongFourth h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold StrongFourth
  intro x H E A R nr sr wx wm we wh wa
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
  have cut : η^2/(τ 9*R^2)∈O := by
    have link : τ 9*E=η := by
      change τ 9*(S*T*z⁻¹)=η
      rw [a9,←mul_assoc,div_mul_cancel₀ _ nsT]
      exact law.az
    have z0 := O.toSubring.mul_mem iv we
    rw [show η=τ 9*E from link.symm,mul_pow,sq (τ 9),mul_assoc,mul_div_mul_left _ _ nv]
    rwa [div_mul_div_comm,←sq R] at z0
  have rb := transportRows st (law.ext.read nS nT) g.ne cut a.rawP a.rawH a.rawG
  have res := (reduceStage st motion g rb closedTests).cone
  have result := res.mul (show (128:K)∈O from natCast_mem O.toSubring 128)
  have img : 8*τ 2*τ 0*τ 14*τ 13=E := by
    change 8*τ 2*τ 0*τ 14*(z⁻¹/4)=S*T*z⁻¹
    rw [a14,←sg];ring
  have ax : τ 9*τ 14=A/S := by
    rw [a9,a14,←div_div,div_mul_cancel₀ _ nT]
  rw [evalCone _ st.frame.sq,img,ax,a12,mul_div_cancel₀ _ (by norm_num : (4:K)≠0)] at result
  exact result

theorem localFourth (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=0) : StrongFourth h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := chart r rows st g hw hu face dq data pole hp hq hn
  obtain ⟨σ,d⟩ := dataOf r rows st g hw hu face dq data a
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have hs : putConstant co s≠0 := by
    rw [data.sign];exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  exact d.fourth co g a mz hs face.speed face.nt

end QSR.Integration.Ord.AxisField.Lower.OriginAS
