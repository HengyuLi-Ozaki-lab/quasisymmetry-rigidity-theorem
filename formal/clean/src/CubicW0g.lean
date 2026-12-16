import ValueW0g
import FiniteW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {k₀ : ℂ}

def Cubic0g : Prop :=
  r.p₂ 1=0 ∧
  ∃ b M : ℝ, realInclusion b = k h ∧ b ≠ 0 ∧
    8*profileN0g r m.a m.b m.lam b + 5*(m.a:ℂ)*(b:ℂ)^2 - 21*(m.a:ℂ)*(m.lam:ℂ)^2 = 0 ∧
    value0g h b = realInclusion M ∧
    ∀ O : ValuationSubring K, ConstantsIn O → U h ∈ O →
      W h^2*(U h-algebraMap ℂ K (finiteL0g m.a m.lam b)) ∈ O

theorem realValue0g (kr : starRingEnd ℂ k₀ = k₀)
    (mem : ∀ O : ValuationSubring K, ConstantsIn O → value0g h k₀ ∈ O) :
    ∃ M : ℝ, value0g h k₀ = realInclusion M := by
  have alg : IsAlgebraic ℂ (value0g h k₀) := by
    by_contra tr
    obtain ⟨O,co,p⟩ := place_over_field ℂ (show Transcendental ℂ (value0g h k₀) from tr)
    exact p (mem O co)
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {value0g h k₀})
  have mk := IntermediateField.mem_adjoin_simple_self ℂ (value0g h k₀)
  rw [eq] at mk
  obtain ⟨z,ez⟩ := IntermediateField.mem_bot.mp mk
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rj : conjugateK (j h) = j h := conjugateK_real (g:=S m) (fun _ => rfl)
  have rt : conjugateK (inc (torsion h)) = inc (torsion h) :=
    conjugateK_real (g:=Pivot.T m) (fun _ => rfl)
  have rv : conjugateK (value0g h k₀) = value0g h k₀ := by
    unfold value0g
    simp only [factorG0g,factorC0g,finiteL0g,center0g,U,shear h,map_add,map_pow,map_div₀,
      map_mul,map_sub,map_ofNat,conjugateK_constant,Complex.conj_ofReal,kr,rk,rj,rt]
  rw [←ez,conjugateK_constant] at rv
  obtain ⟨M,e⟩ := Complex.conj_eq_iff_real.mp ((algebraMap ℂ K).injective rv)
  exact ⟨M,by rw [←ez,e];rfl⟩

theorem cubic0g (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (sh : ∃ (O : ValuationSubring K) (co : ConstantsIn O), Sharp0g h r O co)
    (all : ∀ (O : ValuationSubring K) (co : ConstantsIn O), j h ∉ O →
      Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
        (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co))
    (up : ∀ (O : ValuationSubring K), ConstantsIn O → U h ∉ O → W h ∉ O) :
    Cubic0g h r := by
  obtain ⟨_,_,pr,k₀,s,hk,nk,prof,_⟩ := sh
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  rw [←hk,conjugateK_constant] at rk
  have kr := (algebraMap ℂ K).injective rk
  have bound (O : ValuationSubring K) (co : ConstantsIn O) (mu : U h ∈ O) :
      W h^2*(U h-algebraMap ℂ K (finiteL0g m.a m.lam k₀)) ∈ O := by
    by_cases pole : j h ∈ O
    · have mw : W h ∈ O := by rw [shear h]; exact O.toSubring.mul_mem (co _) pole
      exact O.toSubring.mul_mem (O.pow_mem mw 2) (O.toSubring.sub_mem mu (co _))
    obtain ⟨⟨clock,ra,_⟩,_,_,fc,_⟩ := all O co pole
    have mw : Reduces O (j h/δ (j h)*W h) (-1) := by rw [shear h,mul_left_comm];exact ra
    have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
    have sw : Reduces O (W h)⁻¹ 0 := by
      have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
      rw [shear h,mul_inv]
      simpa only [mul_zero] using ((co.specialize _).inv na).mul clock.sm
    have rt : Reduces O (j h/δ (j h)/(W h)⁻¹) (-1) := by rw [div_inv_eq_mul];exact mw
    exact finite0g h r rows hk nk pr l2 f rank co pole clock rfl (inv_ne_zero nw) sw rt
      (finiteResidue0g h co hk fc mu)
  obtain ⟨M,e⟩ := realValue0g h kr (fun O co => by
    by_cases mu : U h ∈ O
    · exact finiteValue0g h co mu (bound O co mu)
    have out := up O co mu
    have pole : j h ∉ O := fun mj => out (by rw [shear h]; exact O.toSubring.mul_mem (co _) mj)
    have nw : W h ≠ 0 := fun z => out (by rw [z];exact O.zero_mem)
    obtain ⟨p,inv,_⟩ := pole_inverse out
    have sw : (W h)⁻¹ ∈ O := by rw [←eq_inv_of_mul_eq_one_left inv]; exact p.property
    exact commonValue0g h r co hk nw sw (((all O co pole).2.2.2.2 mu).2))
  obtain ⟨b,hb⟩ := Complex.conj_eq_iff_real.mp kr
  subst k₀
  exact ⟨pr,b,M,hk,Complex.ofReal_ne_zero.mp nk,prof,e,bound⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessCubic0g (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        Transcendental ℂ (U h) ∧ Cubic0g h r ∧
        (∃ (O : ValuationSubring K) (co : ConstantsIn O), U h ∉ O ∧ W h ∉ O ∧
          ∃ k₀ s : IsLocalRing.ResidueField O, Reduces O (Third.k h) k₀ ∧ k₀ ≠ 0 ∧
            Reduces O (U h/W h) s ∧ s ≠ 0 ∧
            (putConstant co (m.a:ℂ))^2+k₀^4*s^2=0) ∧
        (∀ (O : ValuationSubring K), ConstantsIn O → U h ∉ O → W h ∉ O) ∧
        (∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O →
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
          (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co))) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg => by
      have tr := transcendentalU0e h ex.trajectory alg
      have all (O : ValuationSubring K) (co : ConstantsIn O) (pole : Third.j h ∉ O) :
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
            (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co) := by
        have pr := principal0b h r rows l2 f rank alg co pole
        have pf := profile0c h l2 f rank co pole pr
        have sm := same0d h r rows alg co pr pf
        have fc := faces0e h r rows alg co pr sm
        refine ⟨pr,pf,sm,fc,fun out => ?_⟩
        have sf := sharp0f h r rows l2 f rank co pole alg pr fc out
        exact ⟨sf,sharp0g h r rows co pr sf⟩
      obtain ⟨O,co,out⟩ := place_over_field ℂ tr
      have sw := poleU0e h r rows l2 f rank alg co out
      have sj : Third.j h ∉ O := by
        intro mem
        apply sw
        rw [Ord.AxisField.Lower.shear h]
        exact O.toSubring.mul_mem (co _) mem
      have up := fun O => poleU0e h r rows l2 f rank alg (O:=O)
      have sh := ((all O co sj).2.2.2.2 out).2
      refine ⟨tr,cubic0g h r rows l2 f rank ⟨O,co,sh⟩ all up,?_,up,all⟩
      obtain ⟨k₀,rk,nk,x⟩ := (all O co sj).2.2.2.1
      obtain ⟨_,s,rs,ns,eq⟩ := x.resolve_left (fun p => out p.1)
      exact ⟨O,co,out,sw,k₀,s,rk,nk,rs,ns,eq⟩⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration

