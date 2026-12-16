import FinalW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {E L : IntermediateField ℂ K}
variable {x y t : K}

theorem onResidue {v : Fin 2 → ResidueField O} {z : Fin 2 → K}
    (co : ConstantsIn O) (rz : ∀ i, Reduces O (z i) (v i))
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ v) :
    ∀ x ∈ IntermediateField.adjoin ℂ (Set.range z), x ∈ O := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ v := ind
  have red (p : MvPolynomial (Fin 2) ℂ) :
      Reduces O (MvPolynomial.aeval z p) (MvPolynomial.aeval v p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
      exact co.specialize c
    | add p q hp hq =>
      rw [map_add,map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
      exact hp.mul (rz i)
  intro x hx
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℂ z x).mp hx
  by_cases hq : q=0
  · rw [hq,map_zero,div_zero]
    exact O.zero_mem
  have ne : MvPolynomial.aeval v q ≠ 0 := fun e => hq (algebraicIndependent_iff.mp hi q e)
  exact as_member ((red p).div (red q) ne)

noncomputable def UnitAt (O : ValuationSubring K) (x : K) :=
  ∃ u : ResidueField O, Reduces O x u ∧ u ≠ 0

theorem UnitAt.mul (a : UnitAt O x) (b : UnitAt O y) : UnitAt O (x*y) := by
  obtain ⟨_,p,h⟩ := a
  obtain ⟨_,q,k⟩ := b
  exact ⟨_,p.mul q,mul_ne_zero h k⟩

theorem UnitAt.div (a : UnitAt O x) (b : UnitAt O y) : UnitAt O (x/y) := by
  obtain ⟨_,p,h⟩ := a
  obtain ⟨_,q,k⟩ := b
  exact ⟨_,p.div q k,div_ne_zero h k⟩

theorem UnitAt.inv (a : UnitAt O x) : UnitAt O x⁻¹ := by
  obtain ⟨_,p,h⟩ := a
  exact ⟨_,p.inv h,inv_ne_zero h⟩

theorem UnitAt.pow (a : UnitAt O x) (k : ℕ) : UnitAt O (x^k) := by
  obtain ⟨_,p,h⟩ := a
  exact ⟨_,p.pow k,pow_ne_zero k h⟩

theorem UnitAt.mem (a : UnitAt O x) : x ∈ O := by
  obtain ⟨_,p,_⟩ := a
  exact as_member p

theorem UnitAt.ne (a : UnitAt O x) : x ≠ 0 := by
  obtain ⟨_,p,h⟩ := a
  exact p.nonzero h

theorem UnitAt.ofInverse (nx : x ≠ 0) (a : x ∈ O) (b : x⁻¹ ∈ O) : UnitAt O x := by
  have r := Reduces.self (⟨_,a⟩ : O)
  refine ⟨_,r,?_⟩
  intro e
  have k : Reduces O (x*x⁻¹) _ := r.mul (Reduces.self (⟨_,b⟩ : O))
  rw [mul_inv_cancel₀ nx,e,zero_mul] at k
  exact zero_ne_one (k.unique (Reduces.one O))

open Polynomial in
theorem peelPoly (inc : ∀ x∈E, x ∈ O) (nt : t ≠ 0) (small : Reduces O t 0)
    (p : E[X]) : aeval t p ≠ 0 → ∃ m : ℕ, UnitAt O (aeval t p/t^m) := by
  refine p.recOnHorner ?_ ?_ ?_
  · rw [map_zero]
    exact fun h => (h rfl).elim
  · intro f a cf ha _ _
    have q := polynomial_mem67 t inc small f.divX
    have z : Reduces O (aeval t f) 0 := by
      have e := f.divX_mul_X_add
      rw [cf,map_zero,add_zero] at e
      rw [← e,map_mul,aeval_X]
      simpa only [mul_zero] using (Reduces.self (⟨_,q⟩ : O)).mul small
    obtain ⟨u,nu,r⟩ := base_unit67 inc a ha
    have v := z.add r
    rw [zero_add] at v
    refine ⟨0,?_⟩
    rw [map_add,aeval_C,pow_zero,div_one]
    exact ⟨_,v,nu⟩
  · intro f _ ih nf
    rw [map_mul,aeval_X] at nf
    obtain ⟨m,h⟩ := ih (left_ne_zero_of_mul nf)
    refine ⟨m+1,?_⟩
    rw [map_mul,aeval_X,pow_succ,mul_div_mul_right _ _ nt]
    exact h

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

