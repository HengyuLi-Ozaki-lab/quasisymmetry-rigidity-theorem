import Assembly106
import ProjectP107
import ProjectH107
import ProjectG107
import Residue107
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


/-- The three first variations on the original field, without a choice
of relative order between the direction and inverse curvature. -/
theorem transfer107 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) : Transfer105 h O i := by
  intro σ z g ns ts s b0 p w1
  obtain ⟨e,az,lp,lh,lg,h2,h5,g3,g5,g9,adjH,adjG⟩ :=
    estimates106 h r rows st tan hw hu nx sm chart ns ts s b0 p w1
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have ri := co.specialize i
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have hP := (two.mul ra).mul lp
  have hH := ((two.neg.mul ri).mul ra).mul lh
  have hG := (two.mul ra).mul lg
  rw [← mul_div_assoc,projectP107 h r chart,mul_zero] at hP
  rw [← mul_div_assoc,projectH107 h r chart adjH,mul_zero] at hH
  rw [← mul_div_assoc,projectG107 h r chart adjG,mul_zero] at hG
  have rw0 := az.mul hw
  rw [zero_mul,div_mul_eq_mul_div] at rw0
  have small {x : K} (hx : x ∈ O) : Reduces O (realInclusion m.a/big95 h i*x) 0 := by
    have u := az.mul (Reduces.self (⟨_,hx⟩:O))
    rw [zero_mul] at u
    exact u
  have q2 := ri.mul (small h2)
  rw [mul_zero,← mul_assoc,← mul_div_assoc] at q2
  have q9 := ri.mul (small g9)
  rw [mul_zero,mul_left_comm] at q9
  exact ⟨residueP107 e rw0 hP,residueH107 co e q2 (small h5) hH,
    residueG107 co e (small g3) (small g5) q9 hG⟩

end QSR.Integration.Ord.AxisField.Lower

