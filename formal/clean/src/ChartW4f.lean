import BlocksW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K}
variable {r : K} {σ : ℕ → K} {v : ResidueField O}

theorem chartData (co : ConstantsIn O) (c : Base139 O σ) (mi : ∀ j, σ j ∈ M)
    (rw₀ : Reduces O (σ 11) v)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ v) (sys : System O M r σ) :
    Data O M r (σ 9) (Transport4c.base σ) (σ 10) (σ 11) ∧
      diffE σ r ∈ M := by
  obtain ⟨_,eq,clock,_,_,_,_,_,_,_,_,dr,mq,_,_,_,y,_,_,ny,_,_,rd,_⟩ := sys
  have nd := rd.nonzero ny
  have ne := mul_ne_zero c.ng nd
  have a := Transport4c.slow c eq
  have e := Transport4c.rate_base c eq
  have ad : ModeW4b O r (-1) (σ 9*σ 10) := by
    refine ⟨?_,ne⟩
    change Reduces O (D r (σ 9*σ 10)/(σ 9*σ 10)) _
    rw [dr,neg_div,div_self ne,Int.cast_neg,Int.cast_one]
    exact (Reduces.one O).neg
  have d : ModeW4b O r (-1) (σ 10) := by
    have g := a.inv.mul ad
    rw [one_div,inv_mul_cancel_left₀ c.ng] at g
    exact g
  have de : ModeW4b O r 0 (Transport4c.base σ * σ 10) := by
    simpa using e.mul d
  have me : Transport4c.base σ ∈ M := mul_mem (mi 13) (pow_mem (mi 1) 2)
  have dw : Reduces O (D r (σ 11)) 0 := by
    have w : D r (σ 11) = Transport4c.base σ * Transport4c.drift σ := eq.w
    rw [w]
    simpa only [zero_mul] using (Transport4c.scale_base c).2.mul
      (Reduces.self (⟨_,(Transport4c.low_coeff c).2⟩ : O))
  exact ⟨⟨clock,mi 9,me,mi 10,⟨mi 11,c.mem 11,dw⟩,⟨y,rd,ny⟩,⟨v,rw₀,tw⟩,a,e,ad,de⟩,
    sub_mem (div_mem (mul_mem clock.mr (clock.closed _ mq)) me) (mul_mem (mi 2) (mi 11))⟩

theorem obtainSeries {i : ℂ} {a b l q j k n : ℝ}
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion a) (hb : σ 3 = realInclusion b)
    (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q)
    (h₀ : σ 6 = realInclusion j) (h₁ : σ 7 = realInclusion k) (h₂ : σ 8 = realInclusion n)
    (sq : i^2 = -1) (na : a ≠ 0) (nd : σ 10 ≠ 0)
    (p : Expansion O σ r i a b l q j k n) :
    ∃ L N : K, separated (σ 10) (σ 11) L N ∧
      ∀ s, SpanW4a O σ s → Tiny134 O s (diffE σ r - (σ 9*L+Transport4c.base σ*N)) := by
  obtain ⟨φ,hp,_,gap⟩ := p
  have pp : (φ:ℂ)=0 ∨ (φ:ℂ)=1 := by rcases hp with rfl|rfl <;> simp
  have sep := splitProfile (σ:=σ) (a:=(a:ℂ)) (b:=(b:ℂ)) (l:=(l:ℂ)) (q:=(q:ℂ))
    (j:=(j:ℂ)) (k:=(k:ℂ)) (n:=(n:ℂ)) sq (Complex.ofReal_ne_zero.mpr na) pp nd
    hi ha hb hl hq h₀ h₁ h₂
  dsimp only at gap
  rw [← quadLink hi ha hb hl hq h₀ h₁ h₂] at gap
  exact ⟨_,_,sep,gap⟩

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

