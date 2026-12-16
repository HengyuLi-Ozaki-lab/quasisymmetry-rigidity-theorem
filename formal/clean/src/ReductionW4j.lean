import FacesW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

variable {σ : ℕ → K}
variable {α β l q₀ j k n₀ : ℝ} {i : ℂ}

def TestResult (O : ValuationSubring K) (M : IntermediateField ℂ K) (r : K)
    (σ : ℕ → K) (α β l q₀ j k n₀ : ℝ) : Prop :=
  ∃ p : ℝ, (p=0 ∨ p=1) ∧ Drift4d.Fits O σ (realInclusion p) ∧
    ∀ R, Table O M r σ R →
      (Test₃ R σ p → q₀=3*l ∧ k=0 ∧ j=β*l/2+(4*p-1)/6 ∧ n₀=α*l/2-α*(7-p)/(3*β)) ∧
      ¬ Test₄ R σ p

theorem tested {w : ResidueField O}
    (co : ConstantsIn O) (c : Base139 O σ) (sys : Drift4d.System O M r σ)
    (cut : Drift4d.Cutoff O M r)
    (ex : Drift4d.Expansion O σ r i α β l q₀ j k n₀)
    (hw : Reduces O (σ 11) w)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion α)
    (hb : σ 3 = realInclusion β) (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q₀)
    (h₀ : σ 6 = realInclusion j) (h₁ : σ 7 = realInclusion k) (h₂ : σ 8 = realInclusion n₀)
    (ab : 0 < α*β) (sq : i^2 = -1) : TestResult O M r σ α β l q₀ j k n₀ := by
  obtain ⟨p,hp,fit,_⟩ := ex
  refine ⟨p,hp,fit,?_⟩
  intro R table
  have h := actualSetup table sys cut c
  refine ⟨?_,reject₄ table h hi sq⟩
  intro test
  have slow := table.slow sys.2.1 hi ha hb hl hq h₀ h₁ h₂ p
  exact Face4h.restriction co hw tw hi ha hb hl hq h₀ h₁ h₂ ab sq
    (by rcases hp with rfl|rfl <;> norm_num) (h.profile ⟨slow,test⟩)

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

