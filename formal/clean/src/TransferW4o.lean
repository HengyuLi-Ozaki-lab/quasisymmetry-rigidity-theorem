import FinalW4p
import RejectW4n
import ColumnsW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}
variable {α β l q₀ j₀ k₀ n₀ p : ℝ} {i₀ : ℂ}

theorem transfer (c : Base139 O σ) (mem : ∀ j, j<16 → normalized σ j∈R)
    (four : Four R (normalized σ)) (hp : p=0 ∨ p=1) (hK : σ 5=3*σ 4) (h1 : σ 7=0)
    (nb : σ 3≠0)
    (h0 : 6*σ 6=3*σ 3*σ 4+(4*realInclusion p-1))
    (h2 : 6*σ 3*σ 8=3*σ 3*σ 2*σ 4-2*σ 2*(7-realInclusion p)) :
    Bad5 R σ p := by
  let τ := normalized σ
  have sq : τ 0^2 = -1 := c.sq
  have te : τ 13 = base σ := chartE σ
  rcases hp with rfl|rfl
  · rw [map_zero] at h0 h2
    obtain ⟨z,hz,t,ht,eq⟩ := profile0 τ R mem sq hK h1
      (by change 6*σ 6 = 3*σ 3*σ 4-1;rw [h0];ring)
      (by change 6*σ 3*σ 8 = 3*σ 3*σ 2*σ 4-14*σ 2;rw [h2];ring) nb
    obtain ⟨u,hu,v,hv,e₀⟩ := column0 mem sq four
    refine ⟨u,hu,v,hv,-z,R.neg_mem hz,-t,R.neg_mem ht,Or.inl ⟨rfl,?_⟩⟩
    change τ 13*det0.eval τ=τ 9*τ 10*u+τ 13^6*v at e₀
    rw [te] at eq e₀
    change final0 (τ 2) (τ 11) (τ 10) (τ 0) (τ 15) (τ 9) (base σ) =
      τ 9*τ 10*u+(base σ)^6*v+τ 9*(base σ)^3*(-z)+τ 9^2*(base σ)^2*(-t)
    linear_combination e₀-eq
  · rw [map_one] at h0 h2
    have eq := profile1 τ R mem sq hK h1
      (by change 6*σ 6 = 3*σ 3*σ 4+3;rw [h0];ring)
      (by change 6*σ 3*σ 8 = 3*σ 3*σ 2*σ 4-12*σ 2;rw [h2];ring) nb
    obtain ⟨u,hu,v,hv,e₀⟩ := column1 mem sq four
    refine ⟨u,hu,v,hv,0,R.zero_mem,0,R.zero_mem,Or.inr ⟨rfl,?_⟩⟩
    change τ 13*det1.eval τ=τ 9*τ 10*u+τ 13^6*v at e₀
    rw [te] at eq e₀
    exact eq.symm.trans e₀

theorem impossible {w : ResidueField O}
    (c : Base139 O σ) (sys : Drift4d.System O M r σ) (cut : Drift4d.Cutoff O M r)
    (mem : ∀ j, j<16 → normalized σ j∈scaledRing σ)
    (four : Four (scaledRing σ) (normalized σ))
    (slice : Face4m.Slice O M r σ α β l q₀ j₀ k₀ n₀)
    (hw : Reduces O (σ 11) w) (nw : w≠0)
    (hi : σ 0 = algebraMap ℂ K i₀) (ha : σ 2 = realInclusion α)
    (hb : σ 3 = realInclusion β) (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q₀)
    (h₀ : σ 6 = realInclusion j₀) (h₁ : σ 7 = realInclusion k₀) (h₂ : σ 8 = realInclusion n₀)
    (ab : 0 < α*β) (sq : i₀^2 = -1) : False := by
  obtain ⟨tab,_,p,hp,fit,⟨v0,v1,v2,v3⟩,_⟩ := slice
  have nb : β≠0 := right_ne_zero_of_mul (ne_of_gt ab)
  have hK : σ 5=3*σ 4 := by rw [hq,hl,v0,map_mul,map_ofNat]
  apply reject5 (actualSetup tab sys cut c) tab c sys fit ha hi sq hK hw nw hp
  apply transfer c mem four hp hK
  · rw [h₁,v1,map_zero]
  · rw [hb];exact (map_ne_zero realInclusion).mpr nb
  · have v : 6*j₀=3*β*l+(4*p-1) := by rw [v2];ring
    have eq := congrArg realInclusion v
    simp only [map_add,map_sub,map_mul,map_ofNat,map_one] at eq
    rw [h₀,hb,hl];exact eq
  · have v : 6*β*n₀=3*β*α*l-2*α*(7-p) := by
      rw [v3]
      field_simp
      ring
    have eq := congrArg realInclusion v
    simp only [map_sub,map_mul,map_ofNat] at eq
    rw [h₂,hb,ha,hl];exact eq

end Face4o
end QSR.Integration.Ord.AxisField.Lower
