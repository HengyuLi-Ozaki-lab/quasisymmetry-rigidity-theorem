import MeanBound24
import PairIdentity24
import Trace24

/-! The physical weight for the magnetic-flow estimates. Its support and
transport derive from the same prepared cutoff as in the Carleman estimate. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.FrontCarleman QSR.RotationVariation
open MeasureTheory Set Filter
open scoped ContDiff Topology

def mass (q χ : Smooth) (b t : ℝ) : Scalar :=
  fun x => Real.exp (t * tag q b x) * χ.value x ^ 2

theorem mass_pos (q χ : Smooth) (b t : ℝ) (x : V) : 0 ≤ mass q χ b t x :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem mass_smooth (q χ : Smooth) (b t : ℝ) : ContDiff ℝ ∞ (mass q χ b t) :=
  (exp_tag_smooth q t b).mul (χ.regular.pow 2)

theorem mass_cont (q χ : Smooth) (b t : ℝ) : Continuous (mass q χ b t) :=
  (mass_smooth q χ b t).continuous

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V}
    {r l ε H : ℝ} {q χ : Smooth} {F : ℝ → V → V} {f : ℝ → ℝ}

theorem mass_support (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (b t : ℝ) : tsupport (mass q χ b t) ⊆ band Ω ψ w r := by
  apply Set.Subset.trans _ prep.cut.support
  exact closure_mono (by
    intro x hx
    change mass q χ b t x ≠ 0 at hx
    exact fun h => hx (by simp [mass,show χ.value x = 0 from h]))

theorem mass_transport (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (b t : ℝ)
    (x : V) (hx : x ∈ band Ω ψ w r) : act B (mass q χ b t) x = 0 := by
  have dE := (exp_tag_smooth q t b).differentiable (by simp) x
  have dχ := χ.regular.differentiable (by simp) x
  unfold mass
  rw [mul_rate B dE (dχ.pow 2),exp_tag_rate,square_rate B dχ,
    (prep.tangent x hx).1,prep.transported x]
  ring

theorem offset_estimates (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (flow : BandFlow (band Ω ψ w r) B F) (hp : 0 < H)
    (sf : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ f (ψ x))
    (hit : ∀ x ∈ band Ω ψ w r, ∃ s ∈ Icc (-H) H, offset B p ψ f (F s x) = 0)
    (t : ℝ) :
    cost (band Ω ψ w r) q χ (baseline l r) t (offset B p ψ f) ≤
      4 * H ^ 2 * cost (band Ω ψ w r) q χ (baseline l r) t (g B p) ∧
    (∫ x in band Ω ψ w r, mass q χ (baseline l r) t x *
      (δ ψ a o x * g B p x + offset B p ψ f x * act B (δ ψ a o) x)) = 0 := by
  let b := baseline l r
  have db : ∀ x ∈ band Ω ψ w r, divergence B x = 0 :=
    fun x hx => he.divZero x (prep.within hx)
  have sb : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ B x :=
    fun _ hx => smoothAt_of_near he.smoothB hx.1
  have sv : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ (offset B p ψ f) x :=
    fun x hx => offset_smooth he hq.flux (prep.within hx) (sf x hx)
  have sg : ∀ x ∈ band Ω ψ w r, ContDiffAt ℝ ∞ (g B p) x :=
    fun _ hx => g_smooth he (prep.within hx)
  have pt := trajectory_bound flow hp sv sg
    (fun x hx => offset_B he hq.flux (prep.within hx) (sf x hx)) hit
  exact ⟨flow_average_bound prep.compact flow db sb (mass_smooth q χ b t) (mass_support prep b t)
    (mass_transport prep b t) (fun x _ => mass_pos q χ b t x) sg
    (fun x hx => (sv x hx).continuousAt.continuousWithinAt) hp pt,
    offset_identity he hq prep sf _ (mass_smooth q χ b t) (mass_support prep b t)
      (mass_transport prep b t)⟩

end QSR.DC.Rate
