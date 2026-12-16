import Point21

/-! A compact cutoff allows a coefficient field that is smooth only at
points of the closed band. No regularity of the band boundary is needed. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target Matrix Set MeasureTheory Filter
open scoped ContDiff Topology
open private integral_div_zero from QSR.TokamakRellich

variable {L : Set V} {f : Scalar} {Y : Target.Field}

theorem product_off (supp : tsupport f ⊆ L) {x : V} (out : x ∉ L) (Y : Target.Field) :
    (fun y => f y • Y y) =ᶠ[𝓝 x] 0 := by
  have hx : x ∉ tsupport f := fun i => out (supp i)
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
  exact (congrArg (fun r : ℝ => r • Y y) hy).trans (zero_smul ℝ (Y y))

theorem compact_product (cL : IsCompact L) (sf : ContDiff ℝ ∞ f)
    (supp : tsupport f ⊆ L) (sY : ∀ x ∈ L, ContDiffAt ℝ ∞ Y x) :
    ContDiff ℝ ∞ (fun y => f y • Y y) ∧ HasCompactSupport (fun y => f y • Y y) := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases ix : x ∈ L
    · exact sf.contDiffAt.smul (sY x ix)
    exact (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq (product_off supp ix Y)
  · apply HasCompactSupport.of_support_subset_isCompact cL
    intro x hx
    by_contra out
    exact hx (product_off supp out Y).self_of_nhds

theorem compact_div (cL : IsCompact L) (sf : ContDiff ℝ ∞ f)
    (supp : tsupport f ⊆ L) (sY : ∀ x ∈ L, ContDiffAt ℝ ∞ Y x) :
    (∫ x in L, divergence (fun y => f y • Y y) x) = 0 := by
  have off : ∀ x ∉ L, divergence (fun y => f y • Y y) x = 0 := by
    intro x hx
    have dz := (product_off supp hx Y).fderiv_eq (𝕜 := ℝ)
    simp [divergence,fieldJet,Matrix.trace,Matrix.diag,dz]
  obtain ⟨sm,hc⟩ := compact_product cL sf supp sY
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero off]
  exact integral_div_zero sm hc

end QSR.DC.Rate
