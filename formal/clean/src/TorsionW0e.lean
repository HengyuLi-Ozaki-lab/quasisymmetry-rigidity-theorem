import OrderUW0e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem transcendentalU0e {A : Ord.Data} (orb : Orbit m A) (alg : IsAlgebraic ℂ (k h)) :
    Transcendental ℂ (U h) := by
  have const {x : K} (q : IsAlgebraic ℂ x) : x ∈ (⊥ : IntermediateField ℂ K) := by
    haveI := IntermediateField.isAlgebraic_adjoin_simple q.isIntegral
    have e := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin ℂ {x})
    rw [← e]
    exact IntermediateField.mem_adjoin_simple_self ℂ x
  have mk := const alg
  have dk : δ (k h) = 0 := by
    obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp mk
    rw [← hb,Derivation.map_algebraMap]
  let E := IntermediateField.adjoin ℂ {j h}
  have low : (⊥ : IntermediateField ℂ K) ≤ E := bot_le
  have mw : W h ∈ E := by
    rw [shear]
    exact mul_mem (E.algebraMap_mem _) (IntermediateField.mem_adjoin_simple_self ℂ (j h))
  intro au
  have dj : δ (j h) ∈ E := (shear_first h (low mk) mw).2.mp (low (const au))
  rcases orbit_nonscalar h orb with x|y
  · apply x
    change δ (k h) ∈ IntermediateField.adjoin ℂ {k h}
    rw [dk]
    exact zero_mem _
  · exact y dj

theorem poleU0e (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (alg : IsAlgebraic ℂ (k h))
    (co : ConstantsIn O) (out : U h ∉ O) : W h ∉ O := by
  intro mw
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {k h})
  have mk := IntermediateField.mem_adjoin_simple_self ℂ (k h)
  rw [eq] at mk
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp mk
  have nb : b ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mp
    (fun e => (show k h ≠ 0 from inc_ne (curvature_nonzero h)) (hb.symm.trans e))
  have dk : δ (k h) = 0 := by rw [← hb, Derivation.map_algebraMap]
  have rk := co.specialize b
  rw [hb] at rk
  have nk := (map_ne_zero (putConstant co)).mpr nb
  have nu : U h ≠ 0 := fun e => out (e.symm ▸ O.zero_mem)
  have nv : δ (U h) ≠ 0 := by
    intro e
    obtain ⟨b',q⟩ := (constant_iff _).mp e
    exact out (q.symm ▸ co b')
  obtain ⟨u',one,_,tiny⟩ := pole_inverse out
  have su : Reduces O (U h)⁻¹ 0 := ⟨u',eq_inv_of_mul_eq_one_left one,tiny⟩
  have ml : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mu : U h ∈ intrinsic h := ml (first_coords h).2.2.1
  have mW : W h ∈ intrinsic h := ml (first_coords h).2.1
  let ν := U h / δ (U h)
  have mm : ν ∈ intrinsic h := div_mem mu (intrinsic_stable h _ mu)
  have nn : ν ≠ 0 := div_ne_zero nu nv
  have norm : ν*δ (U h)/U h=1 := by
    rw [show ν=U h/δ (U h) from rfl,div_mul_cancel₀ _ nv,div_self nu]
  have reg : ν*δ (U h)/U h ∈ O := by rw [norm];exact O.one_mem
  have gen := l2.trans f.second_tuple_layer
  obtain ⟨log,still⟩ := pole_clockW0 gen rank co mu out reg
  have mk := as_member rk
  have mik := as_member (rk.inv nk)
  have r2 : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have dwu : Reduces O (δ (W h)/U h) (-2) := by
    have ma : realInclusion m.a ∈ O := co _
    have mg : δ (W h)+2*U h ∈ O := by
      rw [show δ (W h)+2*U h =
          realInclusion m.a*realInclusion m.lam/(k h)^2 -
          realInclusion m.a^2/(k h)^4 - realInclusion m.a*realInclusion m.b - W h^2 by
        change δ (W h)+2*U h = (algebraMap ℂ K (m.a:ℂ))*(algebraMap ℂ K (m.lam:ℂ))/(k h)^2 -
          (algebraMap ℂ K (m.a:ℂ))^2/(k h)^4 - (algebraMap ℂ K (m.a:ℂ))*(algebraMap ℂ K (m.b:ℂ)) - W h^2
        linear_combination shear_law h]
      simp only [div_eq_mul_inv,← inv_pow]
      exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem
        (O.toSubring.mul_mem (O.toSubring.mul_mem ma (co _)) (O.pow_mem mik 2))
        (O.toSubring.mul_mem (O.pow_mem ma 2) (O.pow_mem mik 4)))
        (O.toSubring.mul_mem ma (co _))) (O.pow_mem mw 2)
    have q := ((Reduces.self (⟨_,mg⟩ : O)).mul su).sub r2
    change Reduces O ((δ (W h)+2*U h)*(U h)⁻¹-2) (_*0-2) at q
    rwa [mul_zero,zero_sub,add_mul,mul_assoc,mul_inv_cancel₀ nu,mul_one,
      add_sub_cancel_right,← div_eq_mul_inv] at q
  have small : Reduces O (ν*U h) 0 := by
    have q := (still _ mW mw).div dwu (neg_ne_zero.mpr two_ne_zero)
    rw [zero_div,div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _
      (div_ne_zero_iff.mp (dwu.nonzero (neg_ne_zero.mpr two_ne_zero))).1] at q
    exact q
  have sn : Reduces O ν 0 := by
    simpa only [mul_assoc,mul_inv_cancel₀ nu,mul_one,zero_mul] using small.mul su
  have dm : δ ν ∈ O := by
    have p := log _ mm
    rwa [mul_div_cancel_left₀ _ nn] at p
  let l := residue O (⟨_,dm⟩ : O)
  have dl : Reduces O (δ ν) l := Reduces.self (⟨_,dm⟩ : O)
  have dz : Reduces O (U h*δ (δ (U h))/(δ (U h))^2) (1-l) := by
    have q := (Reduces.one O).sub dl
    convert q using 1
    rw [show ν=U h/δ (U h) from rfl,deriv_div δ _ _ nv]
    field_simp [nv]
    ring
  have high : l = 2 := orderU0e co mw nu nv small su rk nk dz
    (m0W0d h r co mk)
    (m1W0d h r co mk)
    (m2W0d h r co mk)
    (m3W0d h r co mk)
    (m4W0d h r co mk)
    (m5W0d h r co mk)
    (m6W0d h r co mk)
    (m7W0d h r co mk)
    (m8W0d h r co mk)
    (m9W0d h r co mk)
    (physical0d h r rows dk)
  have fin := pole_finiteW0 gen rank co mu out
  have inc (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (ν*δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (ν*δ ((U h)⁻¹)/(U h)⁻¹) (-1) := by
    rw [show ν*δ ((U h)⁻¹)/(U h)⁻¹ = -(ν*δ (U h)/U h) by
      rw [Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring,norm]
    exact (Reduces.one O).neg
  have slope : Reduces O (ν*δ ν/ν) l := by rwa [mul_div_cancel_left₀ _ nn]
  obtain ⟨n,p,nz,en⟩ := slope75 fin.1 fin.2.1 inc (inv_ne_zero nu) su rfl de
    log still dt mm nn (as_member sn) slope
  rw [high] at en
  apply (show ((n*2+p:ℕ):ResidueField O) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  push_cast
  linear_combination en

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessU0e (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        Transcendental ℂ (U h) ∧
        (∃ (O : ValuationSubring K) (co : ConstantsIn O), U h ∉ O ∧ W h ∉ O ∧
          ∃ k₀ s : IsLocalRing.ResidueField O, Reduces O (Third.k h) k₀ ∧ k₀ ≠ 0 ∧
            Reduces O (U h/W h) s ∧ s ≠ 0 ∧
            (putConstant co (m.a:ℂ))^2+k₀^4*s^2=0) ∧
        (∀ (O : ValuationSubring K), ConstantsIn O → U h ∉ O → W h ∉ O) ∧
        (∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O →
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co)) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg => by
      have tr := transcendentalU0e h ex.trajectory alg
      have all (O : ValuationSubring K) (co : ConstantsIn O) (pole : Third.j h ∉ O) :
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co := by
        have pr := principal0b h r rows l2 f rank alg co pole
        have pf := profile0c h l2 f rank co pole pr
        have sm := same0d h r rows alg co pr pf
        exact ⟨pr,pf,sm,faces0e h r rows alg co pr sm⟩
      refine ⟨tr,?_,fun _ => poleU0e h r rows l2 f rank alg,all⟩
      obtain ⟨O,co,out⟩ := place_over_field ℂ tr
      have sw := poleU0e h r rows l2 f rank alg co out
      have sj : Third.j h ∉ O := by
        intro mem
        apply sw
        rw [Ord.AxisField.Lower.shear h]
        exact O.toSubring.mul_mem (co _) mem
      obtain ⟨k₀,rk,nk,x⟩ := (all O co sj).2.2.2
      obtain ⟨_,s,rs,ns,eq⟩ := x.resolve_left (fun p => out p.1)
      exact ⟨O,co,out,sw,k₀,s,rk,nk,rs,ns,eq⟩⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration
