import QSR.Release2.front_coordinates.physical_crossing
import QSR.Release2.front_coordinates.invariant_periodic

/-! A single choice of physical chart serves the whole-circle frame, angular
coefficients, Cartesian weight, volume conversion, and conditional open zero set. -/
noncomputable section
namespace QSR.FrontEntry
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontVolume QSR.FrontBox
open QSR.FrontCutoff QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport Set Metric Filter
open scoped Topology ContDiff

/-- Data that have actually been constructed before the two remaining source tests. -/
def PhysicalTestRegion (Ω : Set V) (B : Field) (p ψ : Scalar) (y : V) (r : ℝ)
    (H : ℝ→ℝ) (F : Cyl→V) (sign ε : ℝ) : Prop :=
  ∃ (D : PhysicalBox) (R L : Smooth) (O : Set V) (lam T : ℝ), D.period=1 ∧
    D.l₀= -(r/2) ∧ D.l₁=r/2 ∧ D.r₀= -(r/2) ∧ D.r₁=r/2 ∧
    (∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
      D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder) ∧
    IsOpen O ∧ coreCircle F H⊆O ∧ O⊆Ω ∧
    (∀ x∈O,R x=sign*(ψ x-ψ y) ∧ L x=totalPressure p B x-totalPressure p B y) ∧ 0<lam ∧ 1≤T ∧
    ∀ (f : Fin 3→Smooth) (v e : Smooth) (b k : ℝ), 0≤k →
      (∀ i,(f i).CS ∧ tsupport (f i).value⊆O ∩ D.image) → v.CS →
      tsupport v.value⊆D.image → e.CS → (∀ x,e x≠0 → tagPhase lam ε R L x≤b) →
      SliceSources D (tagPhase lam ε R L) T k f v e →
      ∀ x,b<tagPhase lam ε R L x → v x=0 ∧ ∀ i,f i x=0

theorem original_front_geometry {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω,grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω,ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω,ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ J r H F, ActualChart Ω B u p ψ y J r H F ∧
      (∃ c d b ε : ℝ,0<b ∧ b≤r ∧ 0<ε ∧
        PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε ∧
        ∃ h δ : ℝ,0<h ∧ 2*h<b ∧ 0<δ ∧ ∀ w∈closedBall (0:ℝ×ℝ) h,
          δ≤|angularCoefficient F H B p w| ∧ δ≤|sectionSpeed F B w|) ∧
      ∀ sign : ℝ, sign≠0 → ∀ ε : ℝ, PhysicalTestRegion Ω B p ψ y r H F sign ε := by
  obtain ⟨y,iy,ly,J,r,H,F,ch,c,d,b,ε,bp,br,ep,frame⟩ :=
    physical_marked_mean_frame dom eq qs ax axisValue iz pos covered nonconstant pure
  obtain ⟨e,ee,_,δ,dp,_,lb⟩ := ch.nonzero_coefficient_band dom eq qs
  let h := min (b/4) e
  have hp : 0<h := lt_min (by linarith) ee
  refine ⟨y,iy,ly,J,r,H,F,ch,⟨c,d,b,ε,bp,br,ep,frame,h,δ,hp,?_,dp,
    fun w hw => lb w (closedBall_subset_closedBall (min_le_right ..) hw)⟩,?_⟩
  · have small : h≤b/4 := min_le_left ..; linarith
  · intro sign hn ε
    exact ch.physical_slice_crossing dom eq qs hn ε

#print axioms original_front_geometry
end QSR.FrontEntry
