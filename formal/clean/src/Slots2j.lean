import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def signForm2j : Form65 := .mul (.mul (.lit 2) (.atom 2)) (.atom 0)
noncomputable def x0Form2j : Form65 := subHW1j (.lit 1) (.mul (.atom 9) (.atom 1))
noncomputable def x1Form2j : Form65 := subHW1j (.atom 10) (.mul (powHW1j (.atom 9) 2) (.atom 19))
noncomputable def x2Form2j : Form65 := subHW1j (.atom 11) (.mul (powHW1j (.atom 9) 2) (.atom 20))
noncomputable def x3Form2j : Form65 := subHW1j (.atom 12) (.mul (powHW1j (.atom 9) 2) (.atom 21))
noncomputable def v0Form2j : Form65 := .add (.mul signForm2j x0Form2j) (.mul (.atom 9) (.atom 15))
noncomputable def v1Form2j : Form65 := .add (.mul signForm2j x1Form2j) (.mul (.atom 9) (.atom 16))
noncomputable def v2Form2j : Form65 := .add (.mul signForm2j x2Form2j) (.mul (.atom 9) (.atom 17))
noncomputable def v3Form2j : Form65 := .add (.mul signForm2j x3Form2j) (.mul (.atom 9) (.atom 18))
theorem signForm2j_eval (σ : ℕ → K) : signForm2j.eval σ = 2*σ 2*σ 0 := by
  simp only [signForm2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x0Form2j_eval (σ : ℕ → K) : x0Form2j.eval σ = 1-σ 9*σ 1 := by
  simp only [x0Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v0Form2j_eval (σ : ℕ → K) : v0Form2j.eval σ = signForm2j.eval σ*x0Form2j.eval σ+σ 9*σ 15 := by
  simp only [v0Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x1Form2j_eval (σ : ℕ → K) : x1Form2j.eval σ = σ 10-σ 9^2*σ 19 := by
  simp only [x1Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v1Form2j_eval (σ : ℕ → K) : v1Form2j.eval σ = signForm2j.eval σ*x1Form2j.eval σ+σ 9*σ 16 := by
  simp only [v1Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x2Form2j_eval (σ : ℕ → K) : x2Form2j.eval σ = σ 11-σ 9^2*σ 20 := by
  simp only [x2Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v2Form2j_eval (σ : ℕ → K) : v2Form2j.eval σ = signForm2j.eval σ*x2Form2j.eval σ+σ 9*σ 17 := by
  simp only [v2Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x3Form2j_eval (σ : ℕ → K) : x3Form2j.eval σ = σ 12-σ 9^2*σ 21 := by
  simp only [x3Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v3Form2j_eval (σ : ℕ → K) : v3Form2j.eval σ = signForm2j.eval σ*x3Form2j.eval σ+σ 9*σ 18 := by
  simp only [v3Form2j,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

end QSR.Integration.Ord.AxisField.Lower
