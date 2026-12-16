import Check1Ua
import TerminalUa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUa
open PackT Labels0au
set_option maxHeartbeats 780000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 450000
variable {F : Type} [_root_.Field F] [CharZero F]

theorem exclude1 {H Y J : F} (g : Rows1 H Y J) : False := by
  obtain ⟨a,b,c,d⟩ := g
  exact collapse H Y J src1A src1B src1C src1D mult1A mult1B mult1C mult1D rhs1 bezout1 (by decide +kernel)
    a b c d
end QSR.Integration.Ord.AxisField.Lower.SlowUa
