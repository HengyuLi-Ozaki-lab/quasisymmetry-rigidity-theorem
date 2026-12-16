import QSR.Release2.a3_divergence.physical_cramer_matrix
import QSR.Release2.a3_divergence.rotation_recovery

/-! A bilateral rotational zero germ on an original smooth regular magnetic
surface from the two observable labels and a pointwise small Cramer slope. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.ProductPhase
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.Divergence Set Filter Matrix
open scoped Topology ContDiff
open private extend_germ from QSR.Release2.a3_product.physical_tag

theorem good_point_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V} (inside : y∈Ω)
    (reg : grad ψ y≠0) (mark : CramerGood B p ψ y) (a o : V) {σ : ℝ} (sign : σ=1 ∨ σ= -1)
    (known : ∀ᶠ x in 𝓝 y,σ*(ψ x-ψ y)<0 → variation (K a o) B x=0 ∧ act (K a o) ψ x=0) :
    ∀ᶠ x in 𝓝 y,variation (K a o) B x=0 ∧ act (K a o) ψ x=0 := by
  obtain ⟨l,m,data,tiny⟩ := mark
  have cr := data.mono fun _ h => h.2.2
  obtain ⟨P,d,e,g,U,H,prof,hp,dd,ee,gg,rep,sys⟩ := original_cramer_product_system dom eq qs inside reg
    (data.mono fun _ h => h.1) (data.mono fun _ h => h.2.1) cr a o
  obtain ⟨χ,ch⟩ := extend_germ (f:=ψ) (by filter_upwards [dom.isOpen.mem_nhds inside] with x hx using smoothAt_of_near qs.flux.smoothFlux (subset_closure hx))
  have gr : grad χ.value y=grad ψ y := by funext i;exact DFunLike.congr_fun (ch.fderiv_eq (𝕜:=ℝ)) _
  have rank : rankSize d e g y<1 := by
    rw [rankSize,dd.self_of_nhds,ee.self_of_nhds,gg.self_of_nhds]
    unfold sizeFactor at tiny
    rw [slope_eq dom eq qs.flux inside reg prof] at tiny
    dsimp only [multiplier]
    rwa [abs_div,abs_mul,show (2*(|deriv P (ψ y)| *|m y|/|strength B y|)*Real.sqrt (normSq (unitField B y))*
      Real.sqrt (normSq (grad (totalPressure p B) y))) =
      2*|deriv P (ψ y)/strength B y| *Real.sqrt (normSq (unitField B y))*Real.sqrt (normSq (grad (totalPressure p B) y))*|m y|
      by rw [abs_div];ring]
  have sym : Symmetric (rankMatrix d e g) := fun i j =>
    (Smooth.mk.injEq ..).mpr (funext (rank_symmetric d e g i j))
  have van := local_system_crossing (rankMatrix d e g) sym U χ y sign (gr ▸ reg) (sub_pos.mpr rank)
    (rank_lower d e g y) hp.le sys (by
      filter_upwards [known,ch,eventually_all.mpr rep,forward_rotation dom eq qs.flux inside reg a o] with x hx c ru k
      intro negative i
      rw [c,ch.self_of_nhds] at negative
      have two := hx negative
      exact (ru i).trans (congrFun (k two.1 two.2) i))
  apply recover_rotation dom eq qs.flux inside reg cr a o
  filter_upwards [van,eventually_all.mpr rep] with x vx ru
  exact funext fun i => (ru i).symm.trans (vx i)

#print axioms good_point_crossing
end QSR.FrontCramer
