import Witness
import AxisData

/-! The two obstructions in the original quantifiers. In particular no
hypothesis on a supplied witness is silently required of a replacement. -/
noncomputable section
namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.Rotation QSR.Collar QSR.AxisData
open Set Matrix

structure Mark (Ω : Set V) (B : Target.Field) (ψ : Scalar) where
  h : ℝ
  a : ℝ
  b : ℝ
  lam : ℝ
  x : V
  I : Set ℝ
  γ : ℝ → V
  laws : AxisLaws Ω B ψ h a b lam
  arc : MagneticArc Ω B ψ x I γ
  moving : Moving B x
  unit : ∀ s : ℝ, (√h)⁻¹*s ∈ I → UnitLaws B h a b lam (unitCurve h γ) s
  rate : ¬ (deriv (fun t => curvature B (unitCurve h γ t)^2) 0 = 0 ∧ magneticAxisTorsion B x = 0)

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}

theorem round_iff_no_mark (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u) :
    Round Ω ψ ↔ ¬ Nonempty (Mark Ω B ψ) := by
  constructor
  · rintro r ⟨m⟩
    have h := m.arc.points 0 m.arc.origin
    rw [m.arc.mark] at h
    exact m.moving ((strongQS_axis_jerk_zero_iff ho he q (subset_closure h.1) h.2.1).mp
      ((strongQS_axis_circle_iff_jerk_zero ho he q).mp r _ (subset_closure h.1) h.2.1))
  · intro no
    by_contra nr
    obtain ⟨h,a,b,l,x,I,γ,L,A,M,U,R⟩ := nonround_arc ho he q nr
    exact no ⟨⟨h,a,b,l,x,I,γ,L,A,M,U,R⟩⟩

def Axis : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u → Round Ω ψ

def Circle : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u → Round Ω ψ →
    ∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U

theorem conjectureA_iff_axis_circle : ConjectureA ↔ Axis ∧ Circle := by
  constructor
  · intro pr
    constructor
    · intro O F P f v dom eq q
      obtain ⟨_,_,out,hk⟩ := pr O F P dom eq ⟨f,v,q⟩
      exact killing_output_axis_is_circle dom eq q out hk
    · intro O F P f v dom eq q _
      exact pr O F P dom eq ⟨f,v,q⟩
  · rintro ⟨ax,c⟩ O F P dom eq ⟨f,v,q⟩
    exact c O F P f v dom eq q (ax O F P f v dom eq q)

def NoMark : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u → ¬ Nonempty (Mark Ω B ψ)

def WeightedWitnesses : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u → Round Ω ψ →
    ∃ χ U, StrongQS Ω B p χ U ∧ ∃ a c, Centered Ω χ a c ∧ FrontEstimates Ω B p χ a c

theorem conjectureA_iff_no_mark_and_estimates : ConjectureA ↔ NoMark ∧ WeightedWitnesses := by
  rw [conjectureA_iff_axis_circle]
  constructor
  · rintro ⟨ax,c⟩
    exact ⟨fun O F P f v dom eq q => (round_iff_no_mark dom eq q).mp (ax O F P f v dom eq q),
      fun O F P f v dom eq q r => (output_iff_weighted_witness dom eq).mp (c O F P f v dom eq q r)⟩
  · rintro ⟨m,w⟩
    exact ⟨fun O F P f v dom eq q => (round_iff_no_mark dom eq q).mpr (m O F P f v dom eq q),
      fun O F P f v dom eq q r => (output_iff_weighted_witness dom eq).mpr (w O F P f v dom eq q r)⟩

def CollarBound : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a c, Centered Ω ψ a c → FrontEstimates Ω B p ψ a c

theorem weightedWitnesses_of_collarBound (cb : CollarBound) : WeightedWitnesses := by
  rintro O F P f v dom eq q ⟨a,c,r,an,rp,cir⟩
  exact ⟨f,v,q,a,c,⟨an,r,rp,cir⟩,cb O F P f v dom eq q a c ⟨an,r,rp,cir⟩⟩

theorem conjectureA_of_noMark_collarBound (nm : NoMark) (cb : CollarBound) : ConjectureA :=
  conjectureA_iff_no_mark_and_estimates.mpr ⟨nm,weightedWitnesses_of_collarBound cb⟩

end QSR.Integration
