import MixedW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

variable {A d w : K} {v : ResidueField O}
open Polynomial

noncomputable def Rigid (O : ValuationSubring K) (E A d w : K) : Prop :=
  ∀ x ∈ coefficients A d w, ∀ z ∈ coefficients A d w,
    ∀ f : Polynomial ℂ, Tiny134 O (E^2) (A*(x+E*z)-E^2*aeval w f) → f=0

theorem rigid (co : ConstantsIn O) (hw : Reduces O w v)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ v)
    (mw : w ∈ M) (dw : Reduces O (r*δ w) 0) (a : Mixed O M r E A d w) :
    Rigid O E A d w := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  intro x px z pz f e
  have eval : aeval w f ∈ M ∧ Reduces O (aeval w f) (aeval v f) ∧
      Reduces O (r*δ (aeval w f)) 0 := by
    clear e
    induction f using Polynomial.induction_on with
    | C b =>
      rw [aeval_C,aeval_C,Derivation.map_algebraMap,mul_zero]
      exact ⟨M.algebraMap_mem _,co.specialize _,Reduces.zero _⟩
    | add p q hp hq =>
      rw [map_add,map_add,Derivation.map_add,mul_add]
      exact ⟨add_mem hp.1 hq.1,hp.2.1.add hq.2.1,
        by simpa only [zero_add] using hp.2.2.add hq.2.2⟩
    | monomial n b ih =>
      rw [pow_succ,←mul_assoc,map_mul (aeval w) _ Polynomial.X,
        map_mul (aeval v) _ Polynomial.X,aeval_X,aeval_X]
      refine ⟨mul_mem ih.1 mw,ih.2.1.mul hw,?_⟩
      convert (ih.2.1.mul dw).add (hw.mul ih.2.2) using 1
      · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        ring
      · ring
  exact transcendental_iff.mp tw f
    (eval.2.1.unique (a _ px _ pz _ eval.1 (as_member eval.2.1) eval.2.2 e))

theorem actual {σ : ℕ → K} (b : Clock O M r) (c : Base139 O σ)
    (law : ∀ j : ℕ, j < 16 → r*δ (σ j) = (drive131 j).eval σ)
    (mi : ∀ j, σ j ∈ M) {i a b' : ℂ}
    (hi : σ 0 = algebraMap ℂ K i)
    (ha : σ 2 = algebraMap ℂ K a)
    (hb : σ 3 = algebraMap ℂ K b') (graph : GraphW4a O σ)
    (hw : Reduces O (σ 11) v)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant b.co).toAlgebra
          Transcendental ℂ v) :
    Mixed O M r (base σ) (σ 9) (σ 10) (σ 11) ∧ Rigid O (base σ) (σ 9) (σ 10) (σ 11) := by
  have mx := mixed b c law mi (by rw [hi]; exact const_band b i)
    (by rw [ha]; exact const_band b a) (by rw [hb]; exact const_band b b') graph
  refine ⟨mx,rigid b.co hw tw (mi 11) ?_ mx⟩
  rw [(rates law).w]
  simpa only [zero_mul] using
    (scale_base c).2.mul (Reduces.self (⟨_,(low_coeff c).2⟩ : O))

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

