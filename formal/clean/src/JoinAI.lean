import PhysicalAI
import HeightAI
import Convolution2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack PackT.U2 PackT.U2.GenI PackT.Scale2s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open PackT

theorem sixthAI (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) :
    (k h)⁻¹ ^ 6 * readW0q h r rhs2o ∈ O :=
  resultAI h r equations2o (scaled2o r (jets2o co g st (as_member hw) (as_member hu) face))
    (equations2o_zero h r rows) total2o rhs2o nineAI

theorem identifyAI : matchesRawU stripsAI.p residueAI.p = true := by
  decide +kernel

theorem transferAI {σ : ℕ → K} {x : K} (d : PackT.U2.Mod O σ x residueAI) :
    PackT.U2.Mod O σ x stripsAI := by
  intro ok
  obtain ⟨ix,u,iu,cu⟩ := d rfl
  obtain ⟨ns,_,eq⟩ := cu rfl
  refine ⟨ix,u,iu,fun _ => ⟨ns,bounded_spec (by decide +kernel : bounded stripsAI.b stripsAI.p = true),?_⟩⟩
  rw [matchesRawU_spec _ _ identifyAI]
  exact eq

theorem fourthAI (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (bn : b=4*n) (hn : n≠0) : FourthAI h r O s := by
  have iz : z2g h s ∈ O := by
    by_contra h₀
    have hh := pole.mp h₀
    letI : CharZero (ResidueField O) := co.characteristic
    exact mul_ne_zero (by norm_num) hn (bn.symm.trans hh)
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have f := actualAI r g hw face data iz mz
  apply from_stripsAI r rows g f (sixthAI r rows st g hw hu face)
  obtain ⟨qr,qd,qh,d⟩ := reconstructAI f
  exact ⟨qr,qd,qh,transferAI d⟩

end QSR.Integration.Ord.AxisField.Lower
