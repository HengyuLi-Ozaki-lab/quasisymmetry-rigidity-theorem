import ChartW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
set_option profiler.threshold 0
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K} {R S : Subring K}

def scaledRoots (σ : ℕ → K) : Fin 9 → K :=
  let j := σ 9 * σ 10
  ![σ 9,base σ,σ 10,σ 11,σ 1,(σ 1)⁻¹,xi.eval σ/j,zc.eval σ/j,pc.eval σ/j]

def scaledRing (σ : ℕ → K) : Subring K :=
  Subring.closure (Set.range (scaledRoots σ) ∪ Set.range (algebraMap ℂ K))

theorem gen (σ : ℕ → K) (j : Fin 9) : scaledRoots σ j ∈ scaledRing σ :=
  Subring.subset_closure (.inl ⟨j,rfl⟩)

theorem cloIncl {S : Subring K} {f : Fin 9 → K} (gx : ∀ i, f i ∈ S)
    (gc : ∀ y : ℂ, algebraMap ℂ K y∈S) :
    Subring.closure (Set.range f ∪ Set.range (algebraMap ℂ K)) ≤ S := by
  apply Subring.closure_le.mpr
  intro x hx
  rcases hx with ⟨i,rfl⟩|⟨y,rfl⟩
  · exact gx i
  · exact gc y

theorem incR (nd : σ 10≠0) : chartRing σ ≤ scaledRing σ := by
  let S := scaledRing σ
  have drop {x : K} (p : x/(σ 9*σ 10)∈S) : x/σ 9∈S := by
    have d : σ 10∈S := gen σ 2
    rw [← div_div] at p
    have hp := S.mul_mem p d
    rwa [div_mul_cancel₀ _ nd] at hp
  have gx : ∀ i, roots σ i ∈ S := by
    intro i
    fin_cases i
    · exact (show σ 9∈S from gen σ 0)
    · exact (show base σ∈S from gen σ 1)
    · exact (show σ 10∈S from gen σ 2)
    · exact (show σ 11∈S from gen σ 3)
    · exact (show σ 1∈S from gen σ 4)
    · exact (show (σ 1)⁻¹∈S from gen σ 5)
    · exact drop (x:=xi.eval σ) (gen σ 6)
    · exact drop (x:=zc.eval σ) (gen σ 7)
    · exact drop (x:=pc.eval σ) (gen σ 8)
  have gc : ∀ y : ℂ, algebraMap ℂ K y∈S :=
    fun y => Subring.subset_closure (.inr ⟨y,rfl⟩)
  exact cloIncl gx gc

theorem Next.mono (h : Next R A E x) (i : R ≤ S) : Next S A E x := by
  obtain ⟨u,hu,v,hv,e⟩ := h
  exact ⟨u,i hu,v,i hv,e⟩

theorem Layer.mono (h : Layer R r A E x) (i : R ≤ S) : Layer S r A E x := by
  induction h with
  | next hx d => exact .next (i hx) (d.mono i)
  | back hx le _ ih => exact .back (i hx) le ih
  | add _ _ f g => exact f.add g


end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

