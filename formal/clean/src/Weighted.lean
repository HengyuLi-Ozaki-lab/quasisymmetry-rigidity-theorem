import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Last weighted step in CROSSING §7. All arguments of Bounds are energies
(squared norms divided by the squared outer exponential). -/
noncomputable section
namespace QSR.Weighted
open Set MeasureTheory Filter
open scoped Topology

def Bounds (c t x d : ℝ) : Prop :=
  t*x ≤ c*(x+d+1) ∧
  (d ≤ c*x ∨ ∃ g n : ℝ, g ≤ t*c*(x+d+1) ∧
    d ≤ c*x+n ∧ t^2*n ≤ c*(x+g+1))

theorem absorb {c t x d : ℝ} (hc : 1 ≤ c) (ht : 1 ≤ t) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (large : 2*(2*c+2*c^2) ≤ t) (b : Bounds c t x d) : x+d ≤ 1 := by
  have cp : 0 ≤ c := by linarith
  have tp : 0 < t := by linarith
  have sp : 0 ≤ x+d+1 := by linarith
  have cs := mul_nonneg cp sp
  have cc := mul_nonneg cp cs
  have tx := b.1
  have cx := mul_le_mul_of_nonneg_left tx cp
  have td : t*d ≤ c*(x+d+1)+2*c^2*(x+d+1) := by
    rcases b.2 with h | ⟨g,n,hg,hn,htn⟩
    · nlinarith only [mul_le_mul_of_nonneg_left h tp.le,cx,cs,cc]
    have tn : t*n ≤ c*(x+d+1)+c^2*(x+d+1) := by
      apply le_of_mul_le_mul_left _ tp
      have h₁ : x+g+1 ≤ t*(x+d+1)+t*c*(x+d+1) := by
        nlinarith only [hg,hd,mul_le_mul_of_nonneg_right ht sp]
      nlinarith only [htn,mul_le_mul_of_nonneg_left h₁ cp]
    nlinarith only [tn,mul_le_mul_of_nonneg_left hn tp.le,cx]
  have te : t*(x+d) ≤ (2*c+2*c^2)*(x+d+1) := by nlinarith only [tx,td]
  apply le_of_mul_le_mul_left _ tp
  nlinarith only [te,mul_le_mul_of_nonneg_right large sp]

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsOpenPosMeasure] {L W : Set E} {η : ℝ} {φ χ f g : E → ℝ}

def density (φ χ f : E → ℝ) (t : ℝ) (y : E) : ℝ :=
  Real.exp (t*φ y) * (χ y)^2 * (f y)^2

def energy (μ : Measure E) (L : Set E) (φ χ f : E → ℝ) (t : ℝ) : ℝ :=
  ∫ y in L, density φ χ f t y ∂μ

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem density_nonneg (t : ℝ) : 0 ≤ density φ χ f t :=
  fun _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)

omit [μ.IsOpenPosMeasure] [BorelSpace E] [TopologicalSpace E] in
theorem energy_nonneg (t : ℝ) : 0 ≤ energy μ L φ χ f t :=
  integral_nonneg (density_nonneg t)

theorem gap_zero (wo : IsOpen W) (sub : W ⊆ L) (ep : 0 < η)
    (gap : ∀ y ∈ W, χ y = 1 ∧ η ≤ φ y) (cf : ContinuousOn f W)
    (bound : ∀ᶠ t in atTop, IntegrableOn (density φ χ f t) L μ ∧ energy μ L φ χ f t ≤ 1) :
    ∀ y ∈ W, f y = 0 := by
  let F : E → ℝ := fun y => (f y)^2
  have pos : 0 ≤ F := fun _ => sq_nonneg _
  have cf2 : ContinuousOn F W := cf.pow 2
  have low : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ W, Real.exp (t*η)*F y ≤ density φ χ f t y := by
    intro t ht y hy
    obtain ⟨one,ge⟩ := gap y hy
    simp only [density,one,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ge ht)) (sq_nonneg _)
  have fi : IntegrableOn F W μ := by
    obtain ⟨t,⟨hi,_⟩,ht⟩ := (bound.and (eventually_ge_atTop 0)).exists
    refine Integrable.mono' (hi.mono_set sub) (cf2.aestronglyMeasurable wo.measurableSet) ?_
    filter_upwards [ae_restrict_mem wo.measurableSet] with y hy
    rw [Real.norm_of_nonneg (pos y)]
    exact (le_mul_of_one_le_left (pos y) (Real.one_le_exp (mul_nonneg ht ep.le))).trans (low t ht y hy)
  have eq : ∫ y in W, F y ∂μ = 0 := by
    by_contra ne
    let m := ∫ y in W, F y ∂μ
    have mp : 0 < m := lt_of_le_of_ne (integral_nonneg pos) (Ne.symm ne)
    obtain ⟨t,⟨hi,hb⟩,ht,hl⟩ :=
      (bound.and ((eventually_ge_atTop 0).and (eventually_ge_atTop (1 / (η*m))))).exists
    have upper : Real.exp (t*η)*m ≤ 1 := by
      unfold m
      rw [← integral_const_mul]
      exact (setIntegral_mono_on (fi.const_mul _) (hi.mono_set sub) wo.measurableSet (low t ht)).trans
        ((setIntegral_mono_set hi (Eventually.of_forall (density_nonneg t))
          (Eventually.of_forall sub)).trans hb)
    have h₁ := (div_le_iff₀ (mul_pos ep mp)).mp hl
    have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*η)) mp.le
    nlinarith only [mp,upper,h₁,h₂]
  have ae0 := (integral_eq_zero_iff_of_nonneg pos fi).mp eq
  intro y hy
  have hy0 : (f y)^2 = 0 := Measure.eqOn_open_of_ae_eq ae0 wo cf2 continuousOn_const hy
  exact sq_eq_zero_iff.mp hy0

theorem both_zero {c : ℝ} (hc : 1 ≤ c) (wo : IsOpen W) (sub : W ⊆ L) (ep : 0 < η)
    (gap : ∀ y ∈ W, χ y = 1 ∧ η ≤ φ y) (cf : ContinuousOn f W) (cg : ContinuousOn g W)
    (est : ∀ᶠ t in atTop, IntegrableOn (density φ χ f t) L μ ∧
      IntegrableOn (density φ χ g t) L μ ∧ Bounds c t (energy μ L φ χ f t) (energy μ L φ χ g t)) :
    ∀ y ∈ W, f y = 0 ∧ g y = 0 := by
  have both : ∀ᶠ t in atTop, (IntegrableOn (density φ χ f t) L μ ∧ energy μ L φ χ f t ≤ 1) ∧
      (IntegrableOn (density φ χ g t) L μ ∧ energy μ L φ χ g t ≤ 1) := by
    filter_upwards [est,eventually_ge_atTop 1,eventually_ge_atTop (2*(2*c+2*c^2))] with t h ht hl
    have s := absorb hc ht (energy_nonneg t) (energy_nonneg t) hl h.2.2
    exact ⟨⟨h.1,(le_add_of_nonneg_right (energy_nonneg t)).trans s⟩,
      h.2.1,(le_add_of_nonneg_left (energy_nonneg t)).trans s⟩
  exact fun y hy => ⟨gap_zero wo sub ep gap cf (both.mono fun _ h => h.1) y hy,
    gap_zero wo sub ep gap cg (both.mono fun _ h => h.2) y hy⟩

end QSR.Weighted
