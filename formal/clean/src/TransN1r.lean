import EndsN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

open Polynomial in
theorem quadTransN1r {F : Type} [Field F] [Algebra ℂ F] {A B C₀ : ℂ} {w : F}
    (tr : Transcendental ℂ w)
    (rel : algebraMap ℂ F A*w^2+algebraMap ℂ F B*w+algebraMap ℂ F C₀=0) :
    A=0 ∧ B=0 ∧ C₀=0 := by
  let p : Polynomial ℂ := C A*Polynomial.X^2+C B*Polynomial.X+C C₀
  have z : p=0 := by
    by_contra nz
    apply tr
    exact ⟨p,nz,by simpa only [p,aeval_add,aeval_mul,aeval_C,map_pow,aeval_X] using rel⟩
  have l (i : ℕ) := congrArg (fun f : Polynomial ℂ => f.coeff i) z
  refine ⟨?_,?_,?_⟩
  · simpa [p,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using l 2
  · simpa [p,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using l 1
  · simpa [p,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using l 0
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

theorem transN1r (co : ConstantsIn O) (tw : Transcendental ℂ (W h))
    (base : ∀ z ∈ FW1g h, z∈O) {w : ResidueField O} (hw : Reduces O (W h) w) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    Transcendental ℂ w := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  intro alg
  obtain ⟨c,hc⟩ := rootN1o alg
  change putConstant co c=w at hc
  have diff := hw.sub (co.specialize c)
  rw [hc,sub_self] at diff
  have ww : W h ∈ FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have eq := sub_eq_zero.mp (injectW1f base (sub_mem ww ((FW1g h).algebraMap_mem c)) diff)
  rw [eq] at tw
  exact tw (isAlgebraic_algebraMap _)

end QSR.Integration.Ord.AxisField.Lower
