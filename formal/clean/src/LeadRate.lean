import LeadAlgebra

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet
open scoped ContDiff

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def shift (y : Low) : Low := (y.2.1,y.2.2,0)

theorem chain_low (h : Ready u m) (s : ℝ) :
    HasDerivAt (low m) (lowRate (jet m s)) s := by
  have hJ := analytic_J h s
  exact hJ.differentiableAt.hasDerivAt.prodMk
    (hJ.deriv.differentiableAt.hasDerivAt.prodMk hJ.deriv.deriv.differentiableAt.hasDerivAt)

theorem components (h : Ready u m) (s : ℝ) :
    HasDerivAt (fun t => k (low m t)) (d (low m s)) s ∧
    HasDerivAt (fun t => j (low m t)) (e (low m s)) s ∧
    HasDerivAt (fun t => d (low m t)) (i (low m s)) s ∧
    HasDerivAt (fun t => e (low m t)) (f (low m s)) s := by
  have hJ := analytic_J h s
  have x := hJ.differentiableAt.hasDerivAt
  have y := hJ.deriv.differentiableAt.hasDerivAt
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  exact ⟨a.hasFDerivAt.comp_hasDerivAt s x,b.hasFDerivAt.comp_hasDerivAt s x,
    a.hasFDerivAt.comp_hasDerivAt s y,b.hasFDerivAt.comp_hasDerivAt s y⟩

variable (c : Coeff) (h : Ready u m) (s : ℝ)
include h

theorem dt0 :
    HasDerivAt (fun t => t₀ c (low m t)) (dt₀ c (low m s)) s := by
  obtain ⟨K,J,D,E⟩ := components h s
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  refine (((((E.const_add c.b).mul J).mul (K.pow 2)).add
    ((D.mul (J.pow 2)).mul K)).sub (D.div (K.pow 3) (pow_ne_zero 3 hk))).neg.div_const 2
    |>.congr_deriv ?_
  norm_num [dt₀]
  field_simp
  ring

theorem dt1 :
    HasDerivAt (fun t => t₁ c (low m t)) (dt₁ c (low m s)) s := by
  obtain ⟨K,J,D,E⟩ := components h s
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have a := hasDerivAt_const s c.a
  refine ((((((J.pow 2).const_mul c.a).sub_const c.b).sub E).mul (K.pow 2)).add
    (a.div (K.pow 2) (pow_ne_zero 2 hk))).sub (((D.const_mul 2).mul J).mul K)
    |>.div_const 2 |>.congr_deriv ?_
  norm_num [dt₁]
  field_simp
  ring

theorem dt2 :
    HasDerivAt (fun t => t₂ c (low m t)) (dt₂ c (low m s)) s := by
  obtain ⟨K,J,D,E⟩ := components h s
  refine ((((J.const_mul c.a).mul (K.pow 2)).sub (D.mul K)).div_const 2).congr_deriv ?_
  norm_num [dt₂]
  ring

theorem dG :
    HasDerivAt (fun t => g c (low m t)) (dg c (low m s)) s := by
  obtain ⟨K,J,D,E⟩ := components h s
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have a := hasDerivAt_const s c.a
  refine ((a.div (K.pow 2) (pow_ne_zero 2 hk)).sub ((K.pow 2).mul
    ((((J.pow 2).const_mul c.a).const_add c.b).add E))).congr_deriv ?_
  norm_num [dg]
  field_simp
  ring

theorem dwb :
    HasDerivAt (fun t => wb c (low m t)) (dw c (low m s)) s := by
  obtain ⟨K,J,D,E⟩ := components h s
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have g₁ := (D.div K hk).sub (J.const_mul c.a)
  have term := ((g₁.pow 2).const_mul 2).add (((dG c h s).pow 2).div_const 2)
  have a := hasDerivAt_const s c.a
  have part := ((K.pow 2).mul (((J.pow 2).const_mul c.a).const_add c.b)).add
    (a.div (K.pow 2) (pow_ne_zero 2 hk))
  have poly := (((J.mul_const (c.p 1)).const_sub (c.p 0)).add
    ((J.pow 2).mul_const (c.p 2))).sub_const 1
  have t := (((term.add (part.const_mul (c.l/2))).sub_const (c.l^2/2)).sub
    ((K.pow 2).mul poly)).sub ((hasDerivAt_const s (c.p 2)).div (K.pow 2) (pow_ne_zero 2 hk))
  refine t.congr_deriv ?_
  norm_num [dw]
  field_simp
  ring

end QSR.Integration.Ord.Lead
