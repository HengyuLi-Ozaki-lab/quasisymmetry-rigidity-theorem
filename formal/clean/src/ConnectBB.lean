import BranchesBB
import AttachBB
import ProjectBB
import FacesBB
import PlaneBB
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


theorem physicalLocus (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0)
    {ρ : K} {X₀ Y Z A : ResidueField O}
    (nr : ρ≠0) (sr : Reduces O ρ 0)
    (rx : Reduces O (originX h/ρ) X₀) (ry : Reduces O (originE h s/ρ) Y)
    (rz : Reduces O (shift h s/ρ^2) Z) (ra : Reduces O (originA h s/ρ^2) A) :
    LocusBB X₀ (Y/8) (Z/4) (A/putConstant co s) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have wh := sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at wh
  have t1 := as_member (rx.pow 2)
  have t2 := as_member (rx.mul ry)
  have t3 := as_member (ry.pow 2)
  rw [div_pow] at t1 t3
  rw [div_mul_div_comm,←pow_two] at t2
  obtain ⟨st,mv,rb⟩ := a.octStage rows st0 g chart hw hu face mz nz hs (ρ^2)
    ⟨ρ,rfl,nr,sr⟩ (pow_ne_zero _ nr) wh t1 t2 t3 (as_member rz) (as_member ra)
  have u := project8 st mv g rb
  have f := squareFrame st nr sr
  let τ := liftJet h s σ
  let T := (X h)⁻¹*k h^2
  let S := algebraMap ℂ K s
  have law := a.law
  have sg : 2*τ 2*τ 0=S := law.ext.sign
  have a9 : τ 9=originA h s/(S*T) := rfl
  have a12 : τ 12=shift h s/4 := by
    change S*T*(z2g h s)⁻¹/4-centre h s=(S*T*(z2g h s)⁻¹-4*centre h s)/4
    ring
  have a14 : τ 14=T := law.ext.temp
  have img : coreBB τ=originE h s/8 := by
    change τ 2*τ 0*τ 14*((z2g h s)⁻¹/4)=S*T*(z2g h s)⁻¹/8
    rw [a14,←sg];ring
  have ax : τ 9*τ 14=originA h s/S := by
    rw [a9,a14,←div_div,div_mul_cancel₀ _ law.nt]
  have ay : Reduces O (coreBB τ/ρ) (Y/8) := by
    rw [img,div_right_comm]
    exact ry.div (CubicI.num O 8) (by norm_num)
  have az : Reduces O (τ 12/ρ^2) (Z/4) := by
    rw [a12,div_right_comm]
    exact rz.div (CubicI.num O 4) (by norm_num)
  have aa : Reduces O (τ 9*τ 14/ρ^2) (A/putConstant co s) := by
    rw [ax,div_right_comm]
    exact ra.div (co.specialize s) hs
  have xx : Reduces O (τ 10/ρ) X₀ := rx
  exact ⟨profileBB f co xx ay az aa u.b (by decide) gradeBBB readBBB,
    profileBB f co xx ay az aa u.c (by decide) gradeCBB readCBB,
    profileBB f co xx ay az aa u.f (by decide) gradeFBB readFBB,
    profileBB f co xx ay az aa u.e (by decide) gradeEBB readEBB⟩

theorem physicalCone (a : Physical h s O r σ)
    (rows : FieldRows h r) (st0 : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (chart : Chart h O s)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e)
    (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0) (hs : putConstant co s≠0) :
    TangentCone h O s := by
  intro ρ x y z A nr sr rx ry rz ra c'
  have q : c'=co := Subsingleton.elim _ _
  subst c'
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨eq,alt⟩ := (physicalLocus a rows st0 g chart hw hu face mz nz hs nr sr rx ry rz ra).leaves
  refine ⟨?_,?_⟩
  · linear_combination 4*eq
  rcases alt with ⟨z,e⟩|⟨n,e⟩
  · left
    refine ⟨(div_eq_zero_iff.mp z).resolve_right hs,?_⟩
    linear_combination 32*e
  · right
    refine ⟨fun h0 => n (by rw [h0,zero_div]),?_⟩
    linear_combination -4*e

end QSR.Integration.Ord.AxisField.Lower.OriginAS
