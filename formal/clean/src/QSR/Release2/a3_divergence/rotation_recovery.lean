import QSR.Release2.a3_divergence.physical_cramer_patch
import QSR.Release2.a3_divergence.curved_crossing

/-! Observable pressure slope and two-way recovery of the actual rotation
germs on a regular Cramer chart. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.ProductPhase
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.Divergence Set Filter Matrix
open scoped Topology ContDiff
open private grad_regular from QSR.TokamakRegularInterface

def pressureSlope (p ψ : Scalar) (x : V) := (grad p x ⬝ᵥ grad ψ x)/(grad ψ x ⬝ᵥ grad ψ x)
def sizeFactor (B : Field) (p ψ : Scalar) (x : V) :=
  2*|pressureSlope p ψ x/strength B x| *Real.sqrt (normSq (unitField B x))*Real.sqrt (normSq (grad (totalPressure p B) x))

def CramerGood (B : Field) (p ψ : Scalar) (y : V) : Prop :=
  ∃ l m : Scalar,(∀ᶠ x in 𝓝 y,ContDiffAt ℝ ∞ l x ∧ ContDiffAt ℝ ∞ m x ∧ CramerAt B p ψ l m x) ∧
    sizeFactor B p ψ y*|m y|<1

theorem slope_eq {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0)
    {P : ℝ→ℝ} (profile : ∀ x∈closure Ω,p x=P (ψ x)) : pressureSlope p ψ y=deriv P (ψ y) := by
  have jet := (regular_pressure_profile dom eq flux inside profile (grad_regular reg)).2
  have vector : grad p y=deriv P (ψ y) • grad ψ y := by
    funext i;exact DFunLike.congr_fun jet (basisVec i)
  rw [pressureSlope,vector,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀]
  exact dotProduct_self_eq_zero.not.mpr reg

private theorem zero_pressure {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0) (X : Field) :
    ∀ᶠ x in 𝓝 y,act X ψ x=0 → act X p x=0 := by
  obtain ⟨P,profile⟩ := flux.pressureProfile
  have gc : ContinuousAt (grad ψ) y := coordGradient.continuous.continuousAt.comp
    (((smoothAt_of_near flux.smoothFlux (subset_closure inside)).fderiv_right (m:=∞) (by simp)).continuousAt)
  filter_upwards [dom.isOpen.mem_nhds inside,gc.eventually_ne reg] with x ix rx
  have dp := DFunLike.congr_fun (regular_pressure_profile dom eq flux ix profile (grad_regular rx)).2 (X x)
  change act X p x=deriv P (ψ x)*act X ψ x at dp
  intro z
  simp [dp,z]

theorem recover_rotation {Ω : Set V} {B : Field} {p ψ l m : Scalar} (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0)
    (cr : ∀ᶠ x in 𝓝 y,CramerAt B p ψ l m x) (a o : V)
    (zero : ∀ᶠ x in 𝓝 y,corrected (K a o) B p x=0) :
    ∀ᶠ x in 𝓝 y,variation (K a o) B x=0 ∧ act (K a o) ψ x=0 := by
  let X := K a o
  have s : scalarVariation X B p =ᶠ[𝓝 y] 0 := by
    filter_upwards [zero,dom.isOpen.mem_nhds inside] with x zz ix
    rw [scalar_eq_dot eq ix a o,zz,dotProduct_zero,mul_zero];rfl
  filter_upwards [zero,cr,dom.isOpen.mem_nhds inside,s.eventuallyEq_nhds,zero_pressure dom eq flux inside reg X] with x zz cx ix gs pres
  change corrected X B p x=0 at zz
  have ds : act B (scalarVariation X B p) x=0 := by simp [act,gs.fderiv_eq (𝕜:=ℝ)]
  have f := flux_from_cramer dom eq ix cx a o
  change act X ψ x=weight B m x*act B (scalarVariation X B p) x+fluxRow B p l m x (corrected X B p x) at f
  have v : act X ψ x=0 := by simpa only [ds,zz,map_zero,mul_zero,add_zero] using f
  have pp := pres v
  change variation X B x+(act X p x/strength B x) • B x=0 at zz
  exact ⟨by simpa only [pp,zero_div,zero_smul,add_zero] using zz,v⟩

theorem forward_rotation {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {y : V} (inside : y∈Ω) (reg : grad ψ y≠0) (a o : V) :
    ∀ᶠ x in 𝓝 y,variation (K a o) B x=0 → act (K a o) ψ x=0 → corrected (K a o) B p x=0 := by
  filter_upwards [zero_pressure dom eq flux inside reg (K a o)] with x h
  intro w s
  simp [corrected,w,h s]

#print axioms slope_eq
#print axioms recover_rotation
#print axioms forward_rotation
end QSR.FrontCramer
