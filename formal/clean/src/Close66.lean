import Exclude66
import Low66
import Test66B0
import Test66B1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

include p in
theorem only_finite66 (rows : FieldRows h r) : residue O c.e = 1 := by
  rcases c.chart with hz|⟨hz,_⟩
  · rw [hz,map_one]
  obtain ⟨b,e,u1⟩ := normalize66 c hz (nonzero_general h r p c rows)
  obtain ⟨d⟩ := jerk_chart O ((b.e:K)^2*fastT h)
  obtain ⟨_,_,kn,_⟩ := measured_at63 h r p b d rows
  have known : KnownSix h b := fun i hi hl => kn i hi (by omega)
  obtain ⟨P,H,G⟩ := principal_bands66 h r p b rows known
  have L := hidden_band66 h r p b rows known
  exact (exclude_unit66 h r p b rows e u1 P H G L pass66B0 pass66B1).elim

end QSR.Integration.Ord.AxisField.Fast
