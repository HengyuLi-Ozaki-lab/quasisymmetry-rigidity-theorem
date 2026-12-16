import RegularN1o
import FinalN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

def EndsW1o (h : Ready u m) : Prop :=
  EndsW1n h ∧ ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    Reduces O (U h) 0 ∧ Reduces O (inc (torsion h)/k h^2) 0 ∧
    Reduces O (δ (W h)+q68 h+W h^2) 0 ∧ ¬ Reduces O (δ (W h)) 0

theorem endsW1o (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (pole : PoleW1g h) (prev : EndsW1n h) : EndsW1o h := by
  refine ⟨prev,?_⟩
  intro O base st
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  obtain ⟨mu,_,ht⟩ := prev O base st
  have su : Reduces O (U h) 0 := by
    rcases ht with a|a
    · have reg := (pole O base st mu).1 1 O.one_mem (by rw [one_mul];exact a.1)
      exact regularN1o r rows tw base st (fun z hz => by simpa only [one_mul] using reg z hz) a.1 mu
    · exact a.2.1
  have ra := co.specialize (m.a:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rt := su.div ra na
  rw [zero_div,U,mul_div_assoc,mul_div_cancel_left₀ _ (ra.nonzero na)] at rt
  have t := (((ra.mul rl).mul (st.pow 2)).sub ((ra.pow 2).mul (st.pow 4))).sub (su.add su)
  rw [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,mul_zero,sub_zero,zero_add,sub_zero] at t
  have law : Reduces O (δ (W h)+q68 h+W h^2) 0 := by
    convert t using 1
    rw [inv_pow,inv_pow,←div_eq_mul_inv,←div_eq_mul_inv]
    unfold q68
    linear_combination shear_law h
  refine ⟨su,rt,law,?_⟩
  intro small
  have b := law.sub small
  rw [sub_zero,show δ (W h)+q68 h+W h^2-δ (W h)=q68 h+W h^2 by ring] at b
  have ww : W h ∈ FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have eq := injectW1f base (add_mem
    (show q68 h ∈ FW1g h from mul_mem ((FW1g h).algebraMap_mem _) ((FW1g h).algebraMap_mem _))
    (pow_mem ww 2)) b
  apply tw
  exact ⟨Polynomial.X^2+Polynomial.C ((m.a:ℂ)*(m.b:ℂ)),
      by intro zz; have t := congrArg (Polynomial.eval (0:ℂ)) zz
         have f := congrArg (Polynomial.eval (1:ℂ)) zz
         simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
           zero_pow (by decide : 2≠0),one_pow,zero_add,Polynomial.eval_zero] at t f
         rw [t,add_zero] at f
         exact one_ne_zero f,
      by rw [map_add,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_mul,add_comm];exact eq⟩

end QSR.Integration.Ord.AxisField.Lower
