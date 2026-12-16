import MixedW4e
import SliceW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

open Polynomial

noncomputable def Expansion (O : ValuationSubring K) (σ : ℕ → K) (r : K)
    (i : ℂ) (a b l q i₀ i₁ i₂ : ℝ) : Prop :=
  ∃ p : ℝ, (p=0 ∨ p=1) ∧ Fits O σ (realInclusion p) ∧
    let Y := aeval (σ 11) (Transport4c.Test p i a b l q i₀ i₁ i₂)
    let L := termE σ (realInclusion p) Y
    let N := coeffN σ (realInclusion p)/σ 10
    ∀ s, SpanW4a O σ s → Tiny134 O s (diffE σ r - (σ 9*L + Transport4c.base σ*N))

theorem expandMeasured {O : ValuationSubring K} {σ : ℕ → K} {r : K}
    {M : IntermediateField ℂ K} {i : ℂ} {a b l q i₀ i₁ i₂ : ℝ}
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion a) (hb : σ 3 = realInclusion b)
    (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q)
    (h₀ : σ 6 = realInclusion i₀) (h₁ : σ 7 = realInclusion i₁) (h₂ : σ 8 = realInclusion i₂)
    (c : Base139 O σ) (lim : Limits140 O σ) (gr : GraphW4a O σ)
    (sys : System O M r σ) : Expansion O σ r i a b l q i₀ i₁ i₂ := by
  obtain ⟨na,nd,φ,fit,g⟩ := mixed c lim gr sys
  have ex : ∃ p : ℝ, (p=0 ∨ p=1) ∧ φ = realInclusion p := by
    obtain ⟨_,_,_,j⟩ := fit
    rcases j with ⟨z,_⟩|⟨z,_⟩
    · exact ⟨0,.inl rfl,by rw [z,map_zero]⟩
    · exact ⟨1,.inr rfl,by rw [z,map_one]⟩
  obtain ⟨p,hp,rfl⟩ := ex
  refine ⟨p,hp,fit,?_⟩
  intro Y L N s j
  have e := g s j
  have o : coeffL σ (realInclusion p) = σ 10*L := by
    unfold L Y
    rw [←quadLink hi ha hb hl hq h₀ h₁ h₂]
    exact omegaLink σ na _
  rw [o,add_div,←mul_assoc,mul_div_right_comm,mul_div_cancel_right₀ _ nd,
    mul_div_assoc] at e
  exact e

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

