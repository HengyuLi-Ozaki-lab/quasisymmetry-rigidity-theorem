import PowerZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


section Unit
open Polynomial
variable {M : IntermediateField ℂ K} {w dw v dv : ResidueField O}
  {P : ValuationSubring (ResidueField O)}
  [Algebra ℂ (ResidueField O)]

theorem polyJet (cp : ∀ z : ℂ, DiffPair68 M δ O (algebraMap ℂ _ z) 0)
    (pw : DiffPair68 M δ O w dw) (co : ConstantsIn P)
    (st : Reduces P w 0) (idw : dw∈P) (p : Polynomial ℂ) :
    Reduces P (aeval w p) (putConstant co (p.eval 0)) ∧
    ∃ du ∈ P, DiffPair68 M δ O (aeval w p) du := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,eval_C]
    exact ⟨co.specialize a,0,P.zero_mem,cp a⟩
  | add p q hp hq =>
    obtain ⟨rp,dp,mp,xp⟩ := hp
    obtain ⟨rq,dq,mq,xq⟩ := hq
    rw [map_add,eval_add,map_add]
    exact ⟨rp.add rq,dp+dq,P.toSubring.add_mem mp mq,xp.add xq⟩
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul,aeval_X,eval_mul,eval_X,mul_zero,map_zero]
    obtain ⟨rp,dp,mp,xp⟩ := ih
    exact ⟨by simpa only [mul_zero] using rp.mul st,_,
      P.toSubring.add_mem (P.toSubring.mul_mem (as_member rp) idw)
        (P.toSubring.mul_mem (as_member st) mp),xp.mul pw⟩

omit [Algebra ℂ (ResidueField O)] in
theorem powerJet (pw : DiffPair68 M δ O w dw) (nw : w≠0) (n : ℕ) :
    DiffPair68 M δ O (w^n) (w^n*((n:ResidueField O)*dw)/w) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,one_mul,zero_div]
    simpa only [Nat.cast_one] using DiffPair68.num M δ O 1
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    convert ih.mul pw using 1
    field_simp
    ring

theorem logPoly (cp : ∀ z : ℂ, DiffPair68 M δ O (algebraMap ℂ _ z) 0)
    (pw : DiffPair68 M δ O w dw) (co : ConstantsIn P)
    (st : Reduces P w 0) (nw : w≠0) (idw : dw∈P)
    {p : Polynomial ℂ} (np : p≠0) :
    ∃ (n : ℕ) (g : ResidueField O), Reduces P g 0 ∧
      DiffPair68 M δ O (aeval w p) (aeval w p*((n:ResidueField O)*dw+g)/w) := by
  obtain ⟨q,eq,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd np 0
  have nv : q.eval 0 ≠ 0 := fun ev => nd (dvd_iff_isRoot.mpr ev)
  obtain ⟨r,du,md,dq⟩ := polyJet cp pw co st idw q
  have neq := (map_ne_zero (putConstant co)).mpr nv
  have nu := r.nonzero neq
  refine ⟨p.rootMultiplicity 0,w*(du/aeval w q),
    by simpa only [zero_mul] using st.mul ((Reduces.self (⟨du,md⟩:P)).div r neq),?_⟩
  have lift := (powerJet pw nw (p.rootMultiplicity 0)).mul dq
  rw [show aeval w p=w^(p.rootMultiplicity 0)*aeval w q from
    (congrArg (aeval w) eq).trans (by rw [map_mul,map_pow,map_sub,aeval_X,aeval_C,map_zero,sub_zero])]
  convert lift using 1
  field_simp
  ring

theorem logRational (cp : ∀ z : ℂ, DiffPair68 M δ O (algebraMap ℂ _ z) 0)
    (pw : DiffPair68 M δ O w dw) (co : ConstantsIn P)
    (st : Reduces P w 0) (nw : w≠0) (idw : dw∈P)
    (reg : ∀ z∈M, δ z/z∈O) (nv : v≠0)
    (pv : DiffPair68 M δ O v (v*dv))
    (mem : v ∈ IntermediateField.adjoin ℂ {w}) :
    ∃ (a b : ℕ) (e f : ResidueField O), Reduces P e 0 ∧ Reduces P f 0 ∧
      w*dv=(a:ResidueField O)*dw+e-((b:ResidueField O)*dw+f) := by
  obtain ⟨p,q,hv⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ _).mp mem
  have np : p ≠ 0 := by rintro rfl; exact nv (by rw [hv,map_zero,zero_div])
  have nq : q ≠ 0 := by rintro rfl; exact nv (by rw [hv,map_zero,div_zero])
  have uq : aeval w q ≠ 0 := by intro z; exact nv (by rw [hv,z,div_zero])
  have ep : aeval w p=v*aeval w q := ((eq_div_iff uq).mp hv).symm
  obtain ⟨a,e,me,de⟩ := logPoly cp pw co st nw idw np
  obtain ⟨b,f,mf,df⟩ := logPoly cp pw co st nw idw nq
  refine ⟨a,b,e,f,me,mf,?_⟩
  have hz := ((pv.mul df).sub de).vanish reg (sub_eq_zero.mpr ep.symm)
  rw [ep] at hz
  apply mul_left_cancel₀ (mul_ne_zero nv uq)
  field_simp at hz
  linear_combination hz
end Unit


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
