import Assembly77

/-! Independent residue coordinates lift to independent coordinates whose
rational function field lies in the same valuation ring. The inverse of
a small nonzero element then supplies one extra transcendence degree. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000

theorem residue_rank79 {F : Type} [Field F] [Algebra ℂ F]
    {O : ValuationSubring F} {M : IntermediateField ℂ F} (co : ConstantsIn O)
    {k : F} (mk : k ∈ M) (nk : k ≠ 0) (st : Reduces O k⁻¹ 0)
    (v : Fin 3 → ResidueField O) (lift : ∀ i, ∃ z ∈ M, Reduces O z (v i))
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ v) : 4 ≤ Algebra.trdeg ℂ M := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ v := ind
  choose z mz rz using lift
  have red (p : MvPolynomial (Fin 3) ℂ) :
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
  have iz : AlgebraicIndependent ℂ z := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply algebraicIndependent_iff.mp hi
    have r := red p
    rw [hp] at r
    exact r.unique (Reduces.zero O)
  let L := IntermediateField.adjoin ℂ (Set.range z)
  have le : L ≤ M := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact mz i
  have inc : ∀ x ∈ L, x ∈ O := by
    intro x hx
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℂ z x).mp hx
    by_cases hq : q = 0
    · rw [hq,map_zero,div_zero]
      exact O.zero_mem
    have ne : MvPolynomial.aeval v q ≠ 0 := fun e => hq (algebraicIndependent_iff.mp hi q e)
    exact Fast.as_member ((red p).div (red q) ne)
  have tr : Transcendental L k := by
    intro alg
    obtain ⟨n,nn,a,ha,na,unit,_⟩ := algebraic_tie67 O nk alg
    have kn : k^n ∈ O := by
      have prod := O.toSubring.mul_mem (inc _ (L.inv_mem ha)) unit
      rwa [inv_mul_cancel_left₀ na] at prod
    have one := (st.pow n).mul (Reduces.self (⟨_,kn⟩ : O))
    change Reduces O (k⁻¹^n*k^n) (0^n*_) at one
    rw [← mul_pow,inv_mul_cancel₀ nk,one_pow,zero_pow nn,zero_mul] at one
    exact zero_ne_one (one.unique (Reduces.one O))
  have bound := degree_step le mk tr
  have dl : Algebra.trdeg ℂ L = ↑(3:ℕ) := degree_equal iz
  rw [dl] at bound
  norm_num at bound
  exact bound

end QSR.Integration.Ord.AxisField.Lower
