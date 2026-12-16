import ActualAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAC
open FaceZ



theorem rankLift {F : Type} [Field F] [Algebra ℂ F]
    {O : ValuationSubring F} {M : IntermediateField ℂ F} (co : ConstantsIn O)
    {k : F} (mk : k ∈ M) (nk : k ≠ 0) (st : Reduces O k⁻¹ 0)
    (v : Fin 2 → ResidueField O) (lift : ∀ i, ∃ z ∈ M, Reduces O z (v i))
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ v) : 3 ≤ Algebra.trdeg ℂ M := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ v := ind
  choose z mz rz using lift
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
  have dl : Algebra.trdeg ℂ L = ↑(2:ℕ) := degree_equal iz
  rw [dl] at bound
  norm_num at bound
  exact bound


theorem selected (sel : Selected80 h 1) : Algebra.trdeg ℂ (intrinsic h) = 2 := by
    rcases sel with ⟨bad,_⟩|⟨_,a⟩|⟨_,O,co,w,v,η,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cases⟩
    · exact False.elim ((by decide : (1:Fin 7) ≠ 0) bad)
    · exact a
    · rcases cases with ⟨bad,_⟩|⟨_,bad⟩
      · exact False.elim ((by decide : (1:Fin 7) ≠ 2) bad)
      · simp only [Fast80,Mode80,show (1:Fin 7) ≠ 3 by decide,
          show (1:Fin 7) ≠ 4 by decide,show (1:Fin 7) ≠ 5 by decide,
          show (1:Fin 7) ≠ 6 by decide,false_and,or_false,and_false,exists_false] at bad

theorem baseRank (sel : Selected80 h 1) (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    ∀ (L : IntermediateField ℂ (ResidueField O))
      (_ : ∀ x, x ∈ L ↔ ∃ z ∈ intrinsic h, Reduces O z x)
      (w : L) (_ : Transcendental ℂ w) (P : IntermediateField ℂ L)
      (_ : w∈P) (x : L), IsAlgebraic P x := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  intro L mem w tw P mw x
  by_contra tr
  have ind := Fiber.join_pair tw (show Transcendental P x from tr) ⟨⟨w,mw⟩,rfl⟩
  have bound := rankLift co (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)
    (inc_ne (curvature_nonzero h)) st (L.val ∘ ![w,x])
    (fun i => (mem _).mp ((![w,x] i : L).property)) (ind.map' (f:=L.val) L.val.injective)
  rw [selected sel] at bound
  norm_num at bound

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
