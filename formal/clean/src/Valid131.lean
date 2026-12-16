import Imag131
import Discard131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


noncomputable def test131 (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 (keep131 p.code.p))

theorem sound131 {O : ValuationSubring K} {σ : ℕ → K}
    (mem : ∀ j, σ j ∈ O) (sg : Reduces O (σ 1) 0) (sa : Reduces O (σ 9) 0)
    (sq : σ 0 ^ 2 = -1) (p : Form65) (test : test131 p = true) :
    Error130 O (σ 1) (p.eval σ) := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep131 p.code.p) = .nil := by
    cases h : imag131 (keep131 p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 sq (keep131 p.code.p)
  rw [hp] at eq
  have raw := keep_spec131 mem sg sa p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change Error130 O (σ 1) (p.eval σ - 0) at raw
  rwa [sub_zero] at raw

end QSR.Integration.Ord.AxisField.Lower

