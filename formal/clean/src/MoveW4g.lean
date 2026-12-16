import FinalW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

open Polynomial

theorem movingIndependent {F : Type} [_root_.Field F] [Algebra ℂ F]
    (D : Derivation ℂ F F) {w x t : F} (ind : AlgebraicIndependent ℂ ![w,x])
    (dw : D w = 0) (dx : D x = 0) (dt : D t = 1) : AlgebraicIndependent ℂ ![w,x,t] := by
  let E := IntermediateField.adjoin ℂ (Set.range ![w,x])
  let H := IntermediateField.adjoin ℂ (Set.range ![w,x,t])
  have mem (i : Fin 3) : ![w,x,t] i ∈ H :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have eh : E ≤ H := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact mem 0
    · exact mem 1
  have hd : ∀ z ∈ E, D z = 0 := by
    intro z hz
    refine IntermediateField.adjoin_induction ℂ (p:=fun y _ => D y = 0)
      ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact dw
      · exact dx
    · exact fun _ => Derivation.map_algebraMap _ _
    · intro a b _ _ da db
      rw [Derivation.map_add,da,db,add_zero]
    · intro a _ da
      by_cases h : a = 0
      · rw [h,inv_zero,Derivation.map_zero]
      rw [←one_div,deriv_div D _ _ h,Derivation.map_one_eq_zero,da,
        zero_mul,mul_zero,sub_zero,zero_div]
    · intro a b _ _ da db
      rw [Derivation.leibniz,da,db,smul_zero,smul_zero,add_zero]
  have ev (p : E[X]) : D (aeval t p) = aeval t (derivative p) := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,derivative_C,map_zero]
      exact hd _ a.2
    | add p q hp hq =>
      rw [map_add,Derivation.map_add,map_add,map_add,hp,hq]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
        map_mul (aeval t) _ Polynomial.X,map_mul (aeval t) (derivative _) Polynomial.X,
        aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dt,ih]
      ring
  have nt : Transcendental E t := by
    intro alg
    have root := minpoly.aeval E t
    have nz := (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero root
    have q := ev (minpoly E t)
    rw [root,Derivation.map_zero] at q
    exact nz q.symm
  have k := degree_step eh (show t ∈ H from mem 2) nt
  have size : Algebra.trdeg ℂ E = ↑(2:ℕ) := degree_equal ind
  rw [size] at k
  apply independent_at (n:=2)
  norm_num at k ⊢
  exact k

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

