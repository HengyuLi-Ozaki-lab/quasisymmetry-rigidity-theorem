import RowsAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF

noncomputable def coreY : Form65 := .mul (.mul (.mul (.atom 2) (.atom 0)) (.atom 14)) (.atom 13)

noncomputable def anchor (preserve : Bool) (j : ℕ) : Form65 :=
  if j=9 then (if preserve then .atom 9 else .lit 0)
  else if j=10 then coreY
  else if j=11 then .mul (.lit (-2)) (powHW1j coreY 2)
  else if j=12 then .lit 0
  else if j=15 then .add (.mul (.lit (-8)) (powHW1j coreY 2)) (.mul (.lit 8) (powHW1j coreY 3))
  else if j=16 then .lit 0
  else if j=17 then .lit 0
  else .atom j

noncomputable def exactBF (p : Form65) : Bool :=
  p.code.ok && Pack.empty (imag131 p.code.p)

theorem exact_eval {σ : ℕ → K} (sq : σ 0 ^ 2 = -1)
    {p : Form65} (test : exactBF p=true) : p.eval σ=0 := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 p.code.p = .nil := by
    cases h : imag131 p.code.p with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 sq p.code.p
  rw [hp,form_code131 σ p ok] at eq
  exact eq.symm

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
