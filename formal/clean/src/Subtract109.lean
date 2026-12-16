import Assembly108
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K}

theorem subtract109 {E ρ D Z σ a top low : K} {j : ℕ} {b l e : ResidueField O}
    (ne : E ≠ 0) (se : Reduces O (E/σ) e)
    (ra : Reduces O a b)
    (zero : Reduces O ((ρ^j*(top+low)/D/Z)/σ) 0)
    (lo : Reduces O (a*(ρ^j*low/D/Z)/E) l) :
    Reduces O (a*(ρ^j*top/D/Z)/σ) (-(l*e)) := by
  have q := lo.mul se
  rw [div_mul_div_cancel₀ ne] at q
  convert (ra.mul zero).sub q using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

