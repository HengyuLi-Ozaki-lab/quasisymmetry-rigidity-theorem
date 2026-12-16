import FormsP2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem scaledFormP2l_eval (σ : ℕ → K) :
    scaledFormP2l.eval σ = scaledP2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0Form2j.eval σ) (x1Form2j.eval σ) (x2Form2j.eval σ) (x3Form2j.eval σ) (v0Form2j.eval σ) (v1Form2j.eval σ) (v2Form2j.eval σ) (v3Form2j.eval σ) (σ 9) := by
  simp only [scaledFormP2l,scaledP2l,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

theorem thirdFormP2l_eval (σ : ℕ → K) :
    thirdFormP2l.eval σ = thirdP2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21) := by
  simp only [thirdFormP2l,thirdP2l,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]


end QSR.Integration.Ord.AxisField.Lower
