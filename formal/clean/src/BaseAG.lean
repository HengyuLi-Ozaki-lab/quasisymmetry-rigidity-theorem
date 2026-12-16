import WitnessCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def localStep : Form65 := .mul (.atom 9) (.atom 13)
theorem localStep_eval (σ : ℕ → K) : localStep.eval σ=σ 9*σ 13 := by rfl
noncomputable def x0AG : Form65 := subHW1j (.lit 1) (.mul localStep (.atom 1))
noncomputable def x1AG : Form65 := subHW1j (.atom 10) (.mul (powHW1j localStep 2) (.atom 19))
noncomputable def x2AG : Form65 := subHW1j (.atom 11) (.mul (powHW1j localStep 2) (.atom 20))
noncomputable def x3AG : Form65 := subHW1j (.atom 12) (.mul (powHW1j localStep 2) (.atom 21))
noncomputable def v0AG : Form65 := .add (.mul signForm2j x0AG) (.mul (.atom 9) (.atom 15))
noncomputable def v1AG : Form65 := .add (.mul signForm2j x1AG) (.mul (.atom 9) (.atom 16))
noncomputable def v2AG : Form65 := .add (.mul signForm2j x2AG) (.mul (.atom 9) (.atom 17))
noncomputable def v3AG : Form65 := .add (.mul signForm2j x3AG) (.mul (.atom 9) (.atom 18))
theorem x0AG_eval (σ : ℕ → K) : x0AG.eval σ = 1-(σ 9*σ 13)*σ 1 := by
  simp only [x0AG,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v0AG_eval (σ : ℕ → K) : v0AG.eval σ = signForm2j.eval σ*x0AG.eval σ+σ 9*σ 15 := by
  simp only [v0AG,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x1AG_eval (σ : ℕ → K) : x1AG.eval σ = σ 10-(σ 9*σ 13)^2*σ 19 := by
  simp only [x1AG,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v1AG_eval (σ : ℕ → K) : v1AG.eval σ = signForm2j.eval σ*x1AG.eval σ+σ 9*σ 16 := by
  simp only [v1AG,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x2AG_eval (σ : ℕ → K) : x2AG.eval σ = σ 11-(σ 9*σ 13)^2*σ 20 := by
  simp only [x2AG,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v2AG_eval (σ : ℕ → K) : v2AG.eval σ = signForm2j.eval σ*x2AG.eval σ+σ 9*σ 17 := by
  simp only [v2AG,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem x3AG_eval (σ : ℕ → K) : x3AG.eval σ = σ 12-(σ 9*σ 13)^2*σ 21 := by
  simp only [x3AG,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]
theorem v3AG_eval (σ : ℕ → K) : v3AG.eval σ = signForm2j.eval σ*x3AG.eval σ+σ 9*σ 18 := by
  simp only [v3AG,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

structure FitsAG (h : Ready u m) (O : ValuationSubring K) (r : Remaining)
    (η : K) (σ : ℕ → K) : Prop where
  side : Side138 O σ
  at9 : σ 9*σ 13 = η
  a : σ 2 = realInclusion m.a
  b : σ 3 = realInclusion m.b
  lam : σ 4 = realInclusion m.lam
  w : σ 1 = W h
  t : σ 14 = η*k h^2
  c5 : σ 5 = realInclusion r.K₀
  c6 : σ 6 = realInclusion (r.p₂ 0)
  c7 : σ 7 = realInclusion (r.p₂ 1)
  c8 : σ 8 = realInclusion (r.p₂ 2)
  x0 : x0AG.eval σ = η^1*((x2g h))
  x1 : x1AG.eval σ = η^2*(δ (x2g h))
  x2 : x2AG.eval σ = η^3*(δ (δ (x2g h)))
  x3 : x3AG.eval σ = η^4*(δ (δ (δ (x2g h))))
  v0 : v0AG.eval σ = η^1*((y2g h))
  v1 : v1AG.eval σ = η^2*(δ (y2g h))
  v2 : v2AG.eval σ = η^3*(δ (δ (y2g h)))
  v3 : v3AG.eval σ = η^4*(δ (δ (δ (y2g h))))


theorem fitScaled {α z η y : K} (aa : α=η*z) (nz : z≠0) (iz : z⁻¹∈O)
    (x : Tiny134 O (η^2) y) : Tiny134 O (α^2) y := by
  subst α
  rw [mul_pow]
  unfold Tiny134
  rw [← div_div,div_eq_mul_inv,←inv_pow]
  exact smulW1f x (O.pow_mem iz _)

end QSR.Integration.Ord.AxisField.Lower.OriginAG
