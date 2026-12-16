import Low89
import Read89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

noncomputable def xJet89 (i : ℕ) : K := (realInclusion m.a)^i * (eps83 h ^ i * hz83 h i)
noncomputable def yJet89 (i : ℕ) : K := (realInclusion m.a)^i * (eps83 h ^ i * vt83 h i)

theorem slot_x89 (nx : X h ≠ 0) {i : ℕ} (lim : i≤6) :
    eps83 h ^ (i+1) * read55 h r (hx89 i) = xJet89 h i := by
  have q : read55 h r (hx89 i) = realInclusion m.a ^ i * (k h ^ 2 * hor81 h i) := by
    interval_cases i <;> rfl
  have b : beta83 h = eps83 h * k h ^ 2 := by rw [beta83,inv_pow,div_inv_eq_mul]
  rw [q,xJet89,← (normalized84 h nx).2.1 i,b,pow_succ]
  ring

theorem slot_y89 (nx : X h ≠ 0) {i : ℕ} (lim : i≤6) :
    eps83 h ^ (i+1) * read55 h r (vy89 i) = yJet89 h i := by
  have q : read55 h r (vy89 i) = realInclusion m.a ^ i * (k h ^ 2 * ver81 h i) := by
    interval_cases i <;> rfl
  have b : beta83 h = eps83 h * k h ^ 2 := by rw [beta83,inv_pow,div_inv_eq_mul]
  rw [q,yJet89,← (normalized84 h nx).2.2 i,b,pow_succ]
  ring

theorem integral89 (co : ConstantsIn O) {i : ℕ} (bd : PairBound84 h O (eps83 h) i) :
    xJet89 h i ∈ O ∧ yJet89 h i ∈ O := by
  have a : realInclusion m.a ^ i ∈ O := O.pow_mem (co _) i
  exact ⟨O.toSubring.mul_mem a bd.1,O.toSubring.mul_mem a bd.2⟩

theorem first89 (nx : X h ≠ 0) :
    Reduces O (eps83 h^1 * read55 h r (hx89 0)) 1 := by
  rw [slot_x89 h r nx (i:=0) (by decide),xJet89,(normalized84 h nx).1,pow_zero,pow_zero,one_mul,one_mul]
  exact Reduces.one O

end QSR.Integration.Ord.AxisField.Lower
