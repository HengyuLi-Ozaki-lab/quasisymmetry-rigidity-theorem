import MotionW1i
import JetsW1i
import ValueW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {R Y z B1 D : ResidueField O}
theorem vmemW1i : V76 h ∈ intrinsic h :=
  mul_mem (pow_mem (intrinsic_jets h 0).1 2) (mem74 h).1

theorem faceW1i (r : Remaining) (rows : FieldRows h r) (g : MovingW1i h O η R)
    (co : ConstantsIn O)
    {γ : K} (mg : γ∈intrinsic h) (ng : γ≠0)
    (dg : Reduces O (η*δ γ/γ) (-Y))
    (mz : Reduces O (γ*V76 h) z) (mb : Reduces O (γ*k h) B1) (md : Reduces O (γ*X h) D) :
    let a := putConstant co (m.a:ℂ)
    (Y-R)*D=0 ∧ z^2*Y*(2*Y+R-2)+4*D^2*a^2*R*(3*R-2)+a^2*R*B1^2=0 := by
  intro a
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  obtain ⟨t,q⟩ := jet2W1i h g.still g.me g.ne mg ng vmemW1i g.de dg mz
  obtain ⟨d,f⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  refine ⟨?_,valueW1i h r rows co g.st (g.base _ mw) g.te g.one g.dw mz mb md d f t q⟩
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have since := jetW1i h g.still mg ng (low (first_coords h).2.2.2) dg md
  have w := md.mul d
  rw [show γ*X h*(η^2*δ (X h))=γ*η*δ (X h)*(η*X h) by ring,g.one,mul_one] at w
  linear_combination since.unique w

theorem boundW1i (r : Remaining) (rows : FieldRows h r) (g : MovingW1i h O η R)
    {γ : K} (ng : γ ≠ 0) (mk : γ*k h ∈ O) (mx : γ*X h ∈ O) :
    γ*V76 h∈O := by
  by_contra pole
  have co : ConstantsIn O := fun z => g.base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨e,one,_,s⟩ := pole_inverse pole
  have sm : Reduces O (γ*V76 h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have small (v : K) (mv : γ*v ∈ O) : Reduces O ((V76 h)⁻¹*v) 0 := by
    have b := smulW1f sm mv
    rwa [mul_inv,mul_mul_mul_comm,inv_mul_cancel₀ ng,one_mul] at b
  have nv : V76 h≠0 := by intro z;rw [z,mul_zero] at pole;exact pole O.zero_mem
  have mv : (V76 h)⁻¹∈intrinsic h := inv_mem (vmemW1i (h:=h))
  obtain ⟨y,dt⟩ : ∃ y, Reduces O (η*δ (V76 h)⁻¹/(V76 h)⁻¹) y :=
    ⟨_,Reduces.self (⟨_,g.log _ mv⟩:O)⟩
  have dv : Reduces O (η*δ (V76 h)⁻¹/(V76 h)⁻¹) (- -y) := by rwa [neg_neg]
  have unit : Reduces O ((V76 h)⁻¹*V76 h) 1 := by rw [inv_mul_cancel₀ nv];exact Reduces.one O
  have y1 := positiveW1i g mv (inv_ne_zero nv) dv (small _ mk)
  have a := (faceW1i r rows g co mv (inv_ne_zero nv) dv unit (small _ mk) (small _ mx)).2
  apply dominantW1i g.pos y1
  linear_combination a

end QSR.Integration.Ord.AxisField.Lower
