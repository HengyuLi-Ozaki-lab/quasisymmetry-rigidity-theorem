import RunW4m
import SpectralW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

variable {σ : ℕ → K}
variable {α β l q₀ j k n₀ : ℝ} {i : ℂ}

def Slice (O : ValuationSubring K) (M : IntermediateField ℂ K) (r : K)
    (σ : ℕ → K) (α β l q₀ j k n₀ : ℝ) : Prop :=
  Table O M r σ (scaledRing σ) ∧ (∀ z∈scaledRing σ, r * δ z∈scaledRing σ) ∧
  ∃ p : ℝ, (p=0 ∨ p=1) ∧ Drift4d.Fits O σ (realInclusion p) ∧
    (q₀=3*l ∧ k=0 ∧ j=β*l/2+(4*p-1)/6 ∧ n₀=α*l/2-α*(7-p)/(3*β)) ∧
    ¬ Test₄ (scaledRing σ) σ p

theorem sliced {w : ResidueField O}
    (co : ConstantsIn O) (c : Base139 O σ) (sys : Drift4d.System O M r σ)
    (fr : FixedSlots σ) (mi : ∀ j, σ j∈M) (lim : Limits140 O σ)
    (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ)
    (cut : Drift4d.Cutoff O M r)
    (ex : Drift4d.Expansion O σ r i α β l q₀ j k n₀)
    (hw : Reduces O (σ 11) w)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion α)
    (hb : σ 3 = realInclusion β) (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q₀)
    (h₀ : σ 6 = realInclusion j) (h₁ : σ 7 = realInclusion k) (h₂ : σ 8 = realInclusion n₀)
    (ab : 0 < α*β) (sq : i^2 = -1) : Slice O M r σ α β l q₀ j k n₀ := by
  obtain ⟨p,hp,fit,_⟩ := ex
  have table := scaledTable c fr mi lim sys
  have h := actualSetup table sys cut c
  refine ⟨table,scaledClosed c fr mi lim sys,p,hp,fit,?_,reject₄ table h hi sq⟩
  have slow := table.slow sys.2.1 hi ha hb hl hq h₀ h₁ h₂ p
  exact Face4h.restriction co hw tw hi ha hb hl hq h₀ h₁ h₂ ab sq
    (by rcases hp with rfl|rfl <;> norm_num) (profile4 h c sys fit slow ha (detected c fr mi lim sys law))


end Face4m
end QSR.Integration.Ord.AxisField.Lower
