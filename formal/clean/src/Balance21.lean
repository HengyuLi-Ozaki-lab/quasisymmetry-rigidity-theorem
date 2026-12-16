import Weight21
import Compact21

/-! Integrate the angular cancellation in the original Euclidean domain.
No straightening of the B and u flows and no torus change of variables. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.GradedFront
open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff
set_option maxHeartbeats 1500000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {x a o w : V}
  {α β s R r l ε : ℝ} {q χ : Smooth}

def bulk (B u : Target.Field) (p ψ : Scalar) (a o w : V)
    (α l t b : ℝ) (q χ : Smooth) (x : V) :=
  Real.exp (t * tag q b x) * χ x ^ 2 *
    ((2 * t * l * orientation ψ w α * q x * pairing B u x - coefficient B u ψ x) *
      n B u p ψ a o x ^ 2 - 2 * n B u p ψ a o x * forcing B u p ψ a o x)

def weightedFlux (B u : Target.Field) (p ψ : Scalar) (a o : V)
    (t b : ℝ) (q χ : Smooth) (y : V) :=
  (Real.exp (t * tag q b y) * χ y ^ 2) • flux B u p ψ a o y

theorem div_cont {Y : Target.Field} (sm : ContDiff ℝ ∞ Y) :
    Continuous (divergence Y) := by
  have g (i : Idx) : Continuous (fun x => fieldJet Y x i i) :=
    (continuous_apply i).comp (((sm.fderiv_right (m:=∞) (by simp)).clm_apply
      contDiff_const).continuous)
  change Continuous (fun y => divergence Y y)
  simp only [divergence,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
  exact ((g 0).add (g 1)).add (g 2)

theorem weighted_zero (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (front : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (small : r < R) (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (t b : ℝ) :
    IntegrableOn (divergence (weightedFlux B u p ψ a o t b q χ)) (band Ω ψ w r) ∧
    (∫ x in band Ω ψ w r, divergence (weightedFlux B u p ψ a o t b q χ) x) = 0 := by
  have sf := (exp_tag_smooth q t b).mul (χ.regular.pow 2)
  have supp : tsupport (fun y => Real.exp (t * tag q b y) * χ y ^ 2) ⊆ band Ω ψ w r := by
    intro x hx
    apply prep.cut.support
    by_contra off
    refine (show x ∉ tsupport (fun y => Real.exp (t * tag q b y) * χ y ^ 2) from ?_) hx
    apply not_mem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp off] with y hy
    change χ.value y = 0 at hy
    simp [hy]
  have sy (x : V) (hx : x ∈ band Ω ψ w r) :
      ContDiffAt ℝ ∞ (flux B u p ψ a o) x :=
    flux_smooth he hq (prep.within hx) (prep.regular x hx) (front.j_ne small hx) a o
  have sm := (compact_product prep.compact sf supp sy).1
  exact ⟨(div_cont sm).continuousOn.integrableOn_compact prep.compact,
    compact_div prep.compact sf supp sy⟩

end QSR.DC.Rate
