import FinalGh
import FinalStc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {w : ResidueField O}

open Cardinal

theorem residue_lift {con : ConstantsIn O} (b : Time0u.Base h O con w)
    {w z : K} (iw : w∈intrinsic h) (iz : z∈intrinsic h) (nz : z≠0)
    (sz : Reduces O z 0) (mw : w∈O) :
    ∃ A : ℂ, Reduces O w (putConstant con A) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant con).toAlgebra
  have p := Reduces.self (⟨_,mw⟩:O)
  let u := IsLocalRing.residue O (⟨_,mw⟩:O)
  change Reduces O w u at p
  have alg : IsAlgebraic ℂ u := by
    by_contra tr
    let L := IntermediateField.adjoin ℂ {w}
    have red (f : Polynomial ℂ) :
        Reduces O (Polynomial.aeval w f) (Polynomial.aeval u f) := by
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add,map_add]
        exact hp.add hq
      | monomial i b =>
        rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
          Polynomial.aeval_X,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C]
        exact (con.specialize b).mul (p.pow i)
    have inc : ∀ a ∈ L, a∈O := by
      intro a ha
      obtain ⟨v,d,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (α:=w) a).mp ha
      by_cases nd : d=0
      · rw [nd,map_zero,div_zero]
        exact O.zero_mem
      have n : Polynomial.aeval u d≠0 := fun e => tr ⟨d,nd,e⟩
      exact as_member ((red v).div (red d) n)
    have le : L ≤ intrinsic h := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr iw)
    have low : 1 ≤ Algebra.trdeg ℂ L := by
      apply one_le_iff_pos.mpr
      apply pos_of_ne_zero
      intro zero
      haveI : Algebra.IsAlgebraic ℂ L := trdeg_eq_zero_iff.mp zero
      have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L
      have hw : w ∈ L := IntermediateField.mem_adjoin_simple_self ℂ w
      rw [eq] at hw
      obtain ⟨c,e⟩ := IntermediateField.mem_bot.mp hw
      have r := con.specialize c
      rw [e] at r
      have k0 : u=algebraMap ℂ (ResidueField O) c := p.unique r
      exact tr ⟨Polynomial.X-Polynomial.C c,Polynomial.X_sub_C_ne_zero _,by rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,k0,sub_self]⟩
    have up : Algebra.trdeg ℂ L ≤ Algebra.trdeg ℂ (intrinsic h) := by
      letI : Algebra L (intrinsic h) := (IntermediateField.inclusion le).toAlgebra
      haveI : IsScalarTower ℂ L (intrinsic h) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      rw [← trdeg_add_eq (A:=↥(intrinsic h)) ℂ L]
      exact le_self_add
    obtain ⟨g,hg⟩ := generator h b.closed
    have alg := finite_base hg le (le_antisymm (b.rank.trans low) up) (b.rank.trans (by norm_num))
    have mz := alg.2.1 z iz
    obtain ⟨n,nn,a,ha,na,_,u⟩ := algebraic_tie67 O nz mz
    have b := O.toSubring.mul_mem (inc _ ha) u
    rw [mul_inv,←mul_assoc,mul_inv_cancel₀ na,one_mul] at b
    have g := sz.pow n
    rw [zero_pow nn] at g
    have v := smulW1f g b
    rw [mul_inv_cancel₀ (pow_ne_zero n nz)] at v
    exact zero_ne_one (v.unique (Reduces.one O))
  obtain ⟨A,hA⟩ := rootN1o alg
  exact ⟨A,hA.symm ▸ p⟩


end QSR.Integration.Ord.AxisField.Lower.FastGi
