import ReadW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem rateW0m (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O) {q : ℚ}
    (loc : LocalW0l h O q) : q=2 ∧ forceW0m m r≠0 ∧
    Reduces O ((X h)⁻¹*k h^2*realInclusion (forceW0m m r)) (5184*(putConstant co (m.a:ℂ))^4) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨g,C,z,T,sq,cz,_,hZ,_,mL,tiny,vz,eq1,_⟩ := loc
  rw [←cz] at hZ
  have v := readW0m r rows g sq hZ mL vz
  obtain ⟨_,_,eq0,_⟩ := compareW0l r rows g g.co sq mL tiny
  have na : putConstant g.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nv := nonzeroW0m g.pos na eq0 eq1
  have nr := nonzeroIW1i g.pos
  have nf : forceW0m m r≠0 := by
    intro hf
    rw [hf,map_zero,mul_zero,mul_zero] at v
    exact neg_ne_zero.mpr nv (v.unique (Reduces.zero O))
  have rv := v.div (g.bw.pow 3) (pow_ne_zero _ (neg_ne_zero.mpr nr))
  have mW : (X h)⁻¹*W h≠0 := g.bw.nonzero (neg_ne_zero.mpr nr)
  rw [show (X h)⁻¹*k h^2*(((X h)⁻¹*W h)^3*realInclusion (forceW0m m r))/((X h)⁻¹*W h)^3 =
      (X h)⁻¹*k h^2*realInclusion (forceW0m m r) by
      rw [mul_left_comm _ _ (realInclusion _),mul_div_cancel_left₀ _ (pow_ne_zero _ mW)]] at rv
  have rf : Reduces O (realInclusion (forceW0m m r)) _ := co.specialize (forceW0m m r:ℂ)
  have nf' := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr nf)
  have rs := rv.div rf nf'
  rw [mul_div_cancel_right₀ _ (rf.nonzero nf')] at rs
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ds := g.still _ (mul_mem g.me (pow_mem mk 2)) (as_member rs)
  have tv := (logScaleW0l g.toClockW0j).mul rs
  rw [div_mul_cancel₀ _ (mul_ne_zero g.ne (pow_ne_zero 2 nk))] at tv
  have z0 := (mul_eq_zero.mp (tv.unique ds)).resolve_right
    (div_ne_zero (div_ne_zero (neg_ne_zero.mpr nv) (pow_ne_zero _ (neg_ne_zero.mpr nr))) nf')
  have eq : q=2 := by exact_mod_cast (sub_eq_zero.mp z0).symm
  refine ⟨eq,nf,?_⟩
  have clear := clearW0m _ _ _ _ _ eq0 eq1
  have e : (q:ResidueField O)=2 := (sub_eq_zero.mp z0).symm
  let amt (x : ResidueField O) :=
    amountW0m x (putConstant co (m.a:ℂ)) (putConstant co C) T (putConstant co (coefficientW0l m r))
  change (8*(q:ResidueField O)^2-2*q-4)*amt q =
    18*(q:ResidueField O)^2*(q+2)*(185*(q:ResidueField O)^3+378*(q:ResidueField O)^2+216*q+32)*
      (putConstant co (m.a:ℂ))^4 at clear
  change Reduces O ((X h)⁻¹*k h^2*realInclusion (forceW0m m r)) (-amt q/(-(q:ResidueField O))^3) at rv
  rw [e] at clear rv
  convert rv using 1
  apply (eq_div_iff (by norm_num : (-(2:ResidueField O))^3 ≠ 0)).mpr
  linear_combination clear/24

noncomputable def ForcedW0m (h : Ready u m) (r : Remaining) : Prop :=
  (∃ O, JointPoleW0l h O) →
    realCoefficientW0l m r= -(23/2:ℝ) ∧ forceW0m m r≠0 ∧
    ∀ (O : ValuationSubring K) (p : JointPoleW0l h O), LocalW0l h O 2 ∧
      U h∈O ∧ (∃ u, Reduces O (U h) u ∧ u≠0) ∧
      Reduces O ((X h)⁻¹*k h^2*realInclusion (forceW0m m r)) (5184*(putConstant p.1 (m.a:ℂ))^4)

theorem forcedW0m (r : Remaining) (rows : FieldRows h r)
    (profile : PeakW0l h r) : ForcedW0m h r := by
  intro exist
  obtain ⟨q,⟨_,coeff,_,_,all⟩,_⟩ := profile exist
  obtain ⟨O,pole⟩ := exist
  obtain ⟨eq,nf,_⟩ := rateW0m r rows pole.1 (all O pole)
  subst q
  refine ⟨?_,nf,?_⟩
  · rw [coeff]
    norm_num [parameterW0l]
  intro O p
  have local2 := all O p
  have f := (rateW0m r rows p.1 local2).2.2
  refine ⟨local2,?_,?_,f⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,iff2⟩ := local2
    exact not_not.mp (fun b => lt_irrefl _ (iff2.mp b))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,iff1,iff2⟩ := local2
  have mem : U h∈O := not_not.mp (fun b => lt_irrefl _ (iff2.mp b))
  obtain ⟨u,du⟩ : ∃ u, Reduces O (U h) u := ⟨_,Reduces.self (⟨_,mem⟩:O)⟩
  refine ⟨u,du,?_⟩
  rintro rfl
  exact lt_irrefl _ (iff1.mp du)

end QSR.Integration.Ord.AxisField.Lower
