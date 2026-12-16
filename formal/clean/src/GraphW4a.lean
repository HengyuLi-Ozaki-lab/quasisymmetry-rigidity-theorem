import RawGraphW4a
import ReadableW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {aa : ResidueField O}

def GraphZeroW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  JetZeroW4a O σ ∧ ∀ t, SpanW4a O σ t →
    Tiny134 O (σ 9*t) (coreX140.eval σ - trialX0W4a σ) ∧
    Tiny134 O (σ 9*t) (coreV140.eval σ - trialV0W4a σ) ∧
    Tiny134 O (σ 9*t) (coreB140.eval σ - trialB0W4a σ)

def GraphOneW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  JetOneW4a O σ ∧ ∀ t, SpanW4a O σ t →
    Tiny134 O (σ 9*t) (4*coreB140.eval σ - trialB1W4a σ)

def GraphW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  (SpanW4a O σ (σ 9) ∨ SpanW4a O σ (σ 13)) ∧
  BoundW4a O σ (monW4a.eval σ) ∧ ObservedW4a O σ (monW4a.eval σ) ∧
  ∃ γ : ResidueField O, γ ≠ 0 ∧ Reduces O (force140 σ) γ ∧
    ((FirstW4a O σ γ ∧ GraphZeroW4a O σ) ∨ (SecondW4a O σ γ ∧ GraphOneW4a O σ))

theorem graphW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (data : JetsW4a O σ) : GraphW4a O σ := by
  obtain ⟨b,o,γ,ng,rg,m⟩ := data
  refine ⟨?_,b,o,γ,ng,rg,?_⟩
  · rcases O.mem_or_inv_mem (σ 9/σ 13) with p|p
    · exact .inr ⟨p,by rw [div_self c.nz]; exact O.one_mem⟩
    · rw [inv_div] at p
      exact .inl ⟨by rw [div_self c.ng]; exact O.one_mem,p⟩
  rcases m with ⟨m,jets⟩|⟨m,jets⟩
  · refine .inl ⟨m,jets,?_⟩
    intro t j
    rw [← trialX0okW4a,← trialV0okW4a,← trialB0okW4a c]
    exact rawZeroW4a co c ra na b o rg m jets j
  · refine .inr ⟨m,jets,?_⟩
    intro t j
    rw [← trialB1okW4a c]
    exact rawOneW4a co c ra na b o rg m jets j

end QSR.Integration.Ord.AxisField.Lower
