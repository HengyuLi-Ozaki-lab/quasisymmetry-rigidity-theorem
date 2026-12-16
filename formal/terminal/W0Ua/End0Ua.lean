import Check0Ua
import TerminalUa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUa
open PackT Labels0au
set_option maxHeartbeats 780000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 450000
variable {F : Type} [_root_.Field F] [CharZero F]

theorem exclude0 {H Y J : F} (g : Rows0 H Y J) : False := by
  obtain ⟨a,b,c,d⟩ := g
  exact collapse H Y J src0A src0B src0C src0D mult0A mult0B mult0C mult0D rhs0 bezout0 (by decide +kernel)
    a b c d
end QSR.Integration.Ord.AxisField.Lower.SlowUa
