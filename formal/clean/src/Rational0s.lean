import Commute0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

open Polynomial
variable {O : ValuationSubring K} {Y Z : K}

theorem polynomial (co : ConstantsIn O) {c : ℂ}
    (small : Reduces O Y (putConstant co c)) (p : ℂ[X]) :
    Reduces O (aeval Y p) (putConstant co (p.eval c)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,eval_C]
    exact co.specialize a
  | add p q hp hq =>
    rw [map_add,eval_add,map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X,eval_mul,eval_X,map_mul (putConstant co)]
    exact ih.mul small

theorem finite_fibre (tr : Transcendental ℂ Y) (c : ℂ) :
    Y-algebraMap ℂ K c ≠ 0 ∧ ∃ O : ValuationSubring K, ConstantsIn O ∧
      Reduces O (Y-algebraMap ℂ K c) 0 := by
  have tr' : Transcendental ℂ (Y-algebraMap ℂ K c) := by
    intro alg
    exact tr (by simpa using alg.add (isAlgebraic_algebraMap (A:=K) c))
  have nz : Y-algebraMap ℂ K c ≠ 0 := fun he => tr' (he.symm ▸ isAlgebraic_zero)
  obtain ⟨O,base,out⟩ := place_over_field ℂ
    (show Transcendental ℂ ((Y-algebraMap ℂ K c)⁻¹) from fun a => tr' (IsAlgebraic.inv_iff.mp a))
  obtain ⟨e,eq,_,zero⟩ := pole_inverse out
  have he := eq_inv_of_mul_eq_one_left eq
  rw [inv_inv] at he
  exact ⟨nz,O,base,e,he,zero⟩

def Mild (Y Z : K) : Prop :=
  ∀ c : ℂ, ∀ O : ValuationSubring K, ConstantsIn O →
     Reduces O (Y-algebraMap ℂ K c) 0 → Reduces O ((Y-algebraMap ℂ K c)*Z) 0

theorem remove_den (tr : Transcendental ℂ Y) (bound : Mild Y Z)
    (p q : ℂ[X]) (nq : q ≠ 0) (eq : aeval Y p = aeval Y q * Z) :
    ∃ r : ℂ[X], Z = aeval Y r := by
  by_cases sm : q.natDegree=0
  · obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp sm
    have na : a≠0 := by intro e;rw [e,map_zero] at nq;exact nq rfl
    refine ⟨C a⁻¹*p,?_⟩
    rw [aeval_C] at eq
    rw [map_mul,aeval_C,map_inv₀,eq,inv_mul_cancel_left₀ ((_root_.map_ne_zero _).mpr na)]
  have nd : q.degree ≠ 0 := fun e => sm (by simp [Polynomial.natDegree,e])
  obtain ⟨c,root⟩ := IsAlgClosed.exists_root q nd
  obtain ⟨q',qeq⟩ := dvd_iff_isRoot.mpr root
  obtain ⟨nz,O,co,van⟩ := finite_fibre tr c
  have small := co.shift van
  rw [qeq,map_mul,map_sub,aeval_X,aeval_C] at eq
  have hp : p.IsRoot c := by
    have v := (bound c O co van).mul (polynomial co small q')
    rw [zero_mul,mul_right_comm,←eq] at v
    exact (map_eq_zero_iff _ (putConstant co).injective).mp ((polynomial co small p).unique v)
  obtain ⟨p',peq⟩ := dvd_iff_isRoot.mpr hp
  rw [peq,map_mul,map_sub,aeval_X,aeval_C,mul_assoc] at eq
  have nn : q'≠0 := fun e => nq (qeq.trans (by rw [e,mul_zero]))
  exact remove_den tr bound p' q' nn (mul_left_cancel₀ nz eq)
termination_by q.natDegree
decreasing_by rw [qeq,natDegree_mul (X_sub_C_ne_zero c) nn,natDegree_X_sub_C];omega

theorem at_infinity (co : ConstantsIn O) (outside : Y∉O)
    (p : ℂ[X]) (lim : Reduces O (aeval Y p/Y) 0) : p.natDegree=0 := by
  by_contra ne
  have ny : Y≠0 := by rintro rfl;exact outside O.zero_mem
  obtain ⟨e,eq,_,zero⟩ := pole_inverse outside
  have sm : Reduces O Y⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left eq,zero⟩
  letI : Invertible Y := invertibleOfNonzero ny
  have h := eval₂_reverse_mul_pow (algebraMap ℂ K) Y p
  rw [invOf_eq_inv] at h
  have eq' : aeval (Y⁻¹) p.reverse = aeval Y p/Y * (Y⁻¹)^(p.natDegree-1) := by
    rw [aeval_def,aeval_def,←h]
    obtain ⟨n,hp⟩ := Nat.exists_eq_succ_of_ne_zero ne
    rw [hp,Nat.succ_sub_one,pow_succ,inv_pow]
    field_simp
    exact .inl (mul_comm _ _)
  have p0 := polynomial co (c:=0) (Y:=Y⁻¹) (by rwa [map_zero]) p.reverse
  rw [eq',← coeff_zero_eq_eval_zero,coeff_zero_reverse] at p0
  have a := lim.mul (sm.pow (p.natDegree-1))
  rw [zero_mul] at a
  have nil := leadingCoeff_eq_zero.mp ((map_eq_zero_iff _ (putConstant co).injective).mp (p0.unique a))
  exact ne (by rw [nil,natDegree_zero])

theorem vanish (tr : Transcendental ℂ Y) (mem : Z∈IntermediateField.adjoin ℂ {Y})
    (bound : Mild Y Z)
    (lim : ∀ O : ValuationSubring K, ConstantsIn O → Y∉O → Reduces O (Z/Y) 0)
    (zero : ∀ O : ValuationSubring K, ConstantsIn O → Reduces O Y 0 → Reduces O Z 0) : Z=0 := by
  by_contra bad
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ _).mp mem
  have nz : aeval Y q ≠ 0 := fun e => bad (by rw [eq,e,div_zero])
  have nq : q ≠ 0 := fun e => nz (by rw [e,map_zero])
  obtain ⟨r,hr⟩ := remove_den tr bound p q nq (by rw [eq,mul_div_cancel₀ _ nz])
  obtain ⟨O,co,out⟩ := place_over_field ℂ tr
  obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (at_infinity co out r (hr ▸ lim O co out))
  rw [aeval_C] at hr
  obtain ⟨_,P,b,v⟩ := finite_fibre tr 0
  rw [map_zero,sub_zero] at v
  have zz := zero P b v
  rw [hr] at zz
  have e := (map_eq_zero_iff _ (putConstant b).injective).mp ((b.specialize c).unique zz)
  exact bad (by rw [hr,e,map_zero])

end QSR.Integration.Ord.AxisField.Lower.Time0s
