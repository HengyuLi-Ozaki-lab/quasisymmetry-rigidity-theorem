import PairOffset24
import Mean24

/-! Flux-label integration by parts on a closed band. All support and
divergence arguments are supplied by mean_zero and compact_div. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation Set Filter MeasureTheory
open scoped ContDiff Topology

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {r l ε : ℝ} {q χ : Smooth} {f : ℝ → ℝ}

theorem offset_product (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (sf : ContDiffAt ℝ ∞ f (ψ x)) (a o : V) :
    act B (fun y => δ ψ a o y * offset B p ψ f y) x =
      δ ψ a o x * g B p x + offset B p ψ f x * act B (δ ψ a o) x := by
  have sd := (δ_smooth hq ix a o).differentiableAt (by simp)
  have so := (offset_smooth he hq.flux ix sf).differentiableAt (by simp)
  rw [mul_rate B sd so,offset_B he hq.flux ix sf,add_comm,mul_comm (act B (δ ψ a o) x)]

theorem offset_identity (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (sf : ∀ y ∈ band Ω ψ w r, ContDiffAt ℝ ∞ f (ψ y))
    (φ : Scalar) (sm : ContDiff ℝ ∞ φ) (supp : tsupport φ ⊆ band Ω ψ w r)
    (wt : ∀ x ∈ band Ω ψ w r, act B φ x = 0) :
    (∫ x in band Ω ψ w r, φ x * (δ ψ a o x * g B p x +
      offset B p ψ f x * act B (δ ψ a o) x)) = 0 := by
  let G := fun y => δ ψ a o y * offset B p ψ f y
  have sg : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ G x :=
    fun x hx => (δ_smooth hq (prep.within hx) a o).mul
      (offset_smooth he hq.flux (prep.within hx) (sf x hx))
  have db : ∀ x ∈ band Ω ψ w r, divergence B x = 0 :=
    fun x hx => he.divZero x (prep.within hx)
  have sb : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ B x :=
    fun _ hx => smoothAt_of_near he.smoothB hx.1
  refine Eq.trans (setIntegral_congr_fun prep.compact.measurableSet ?_)
    (mean_zero prep.compact db sb sm supp wt sg)
  intro x hx
  exact congrArg (fun z => φ x * z) (offset_product he hq (prep.within hx) (sf x hx) a o).symm

end QSR.DC.Rate
