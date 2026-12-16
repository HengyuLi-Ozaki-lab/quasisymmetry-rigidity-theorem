import Symbol
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

theorem formal_zero (z : Pair) (x : Jet) : formalD z 0 x = 0 := by
  have h : HasFDerivAt (0 : Jet → ℝ) (0 : Jet →L[ℝ] ℝ) x := hasFDerivAt_const _ _
  rw [formalD,h.fderiv]
  rfl

theorem frame_rate (z : Pair) (x : Jet) (hk : k x.1 ≠ 0) :
    formalD z (fun t => 1 / k t.1) x = -d x.1/k x.1^2 ∧
    formalD z (fun t => k t.1 * j t.1) x = d x.1*j x.1+k x.1*e x.1 ∧
    formalD z (fun t => k t.1) x = d x.1 := by
  have l := (hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).fst
  have v : HasFDerivAt (fun t : Jet => k t.1) _ x := l.fst
  have w : HasFDerivAt (fun t : Jet => j t.1) _ x := l.snd
  have a := (hasDerivAt_inv hk).comp_hasFDerivAt x v
  simp only [Function.comp_def] at a
  have b := v.mul w
  unfold formalD
  simp only [one_div]
  rw [a.fderiv,b.fderiv,v.fderiv]
  simp [ContinuousLinearMap.smul_apply,lowRate,d,e,mul_comm,div_eq_mul_inv,add_comm]

variable (c : Coeff) (r : Remaining) (z : Pair) (x : Jet) (hk : k x.1 ≠ 0)
include hk
theorem cf_BX : (cf c r z).BX x = (1,U₀ c x.1,V₁ c x.1) := by
  rw [cf,(magnetic_columns (config c r z) x hk (formal_zero _ _)).1]
  obtain ⟨a,b,_⟩ := frame_rate z x hk
  simp only [config,a,b,U₀,V₁,V₀,mul_assoc]

theorem cf_BY : (cf c r z).BY x = (0,W₁ c x.1,Z₁ c x.1) := by
  rw [cf,(magnetic_columns (config c r z) x hk (formal_zero _ _)).2]
  simp only [config,(frame_rate z x hk).2.2,W₁,W₀,Z₁]

end QSR.Integration.Ord.Lead
