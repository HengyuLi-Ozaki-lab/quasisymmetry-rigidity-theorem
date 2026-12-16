import DataW0d
import LimitW0d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem physical0d (r : Remaining) (rows : FieldRows h r)
    (dk : δ (k h)=0) :
    let c0 := read55 h r c0W0d
    let c1 := read55 h r c1W0d
    let c2 := read55 h r c2W0d
    let c3 := read55 h r c3W0d
    let c4 := read55 h r c4W0d
    let c5 := read55 h r c5W0d
    let c6 := read55 h r c6W0d
    let c7 := read55 h r c7W0d
    let c8 := read55 h r c8W0d
    let c9 := read55 h r c9W0d
    let w := W h
    let u := U h
    let v := δ u
    let z := δ v
    8*k h^12*(-(w^2*u^2)+5*w*u*v+2*u*z+2*v^2) + (c0*w^2*u + c1*w^2 + c2*w*u + c3*w*v + c4*w + c5*u^3 + c6*u^2 + c7*u + c8*z + c9) = 0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 w x v z
  have e := zero_spec (code_specW0d h r dk checkTerm0d) (basis_ne h r) certificate0d
  change read55 h r (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) (.pow (.atom 0) 8)) *
      read55 h r originalP59 - (read55 h r top0d + read55 h r tail0d)=0 at e
  have vanish : read55 h r originalP59=0 := rowP_zero h r rows
  rw [vanish,mul_zero,zero_sub,neg_eq_zero] at e
  have hw : read55 h r w0d = W h := (shear h).symm
  have hu : read55 h r u0d = U h := by
    let a := algebraMap ℂ K (m.a:ℂ)
    let b := algebraMap ℂ K (m.b:ℂ)
    let lam := algebraMap ℂ K (m.lam:ℂ)
    change (a*lam/k h^2-a^2/k h^4 - (δ (read55 h r w0d) + a*b+(read55 h r w0d)^2))/((2:ℕ):K) = U h
    rw [hw,Nat.cast_ofNat]
    apply (div_eq_iff two_ne_zero).mpr
    rw [shear_law h]
    ring
  let w₀ := read55 h r w0d
  let u₀ := read55 h r u0d
  change ((8:ℕ):K)*k h^12*(-(w₀^2*u₀^2)+((5:ℕ):K)*w₀*u₀*δ u₀ + ((2:ℕ):K)*u₀*δ (δ u₀) + ((2:ℕ):K)*(δ u₀)^2) +
    (c0*w₀^2*u₀ + c1*w₀^2 + c2*w₀*u₀ + c3*w₀*δ u₀ + c4*w₀ + c5*u₀^3 + c6*u₀^2 + c7*u₀ + c8*δ (δ u₀) + c9)=0 at e
  dsimp only [w₀,u₀] at e
  rw [hw,hu] at e
  push_cast at e
  exact e

def Same0d (O : ValuationSubring K) : Prop :=
  U h / j h ∈ O ∧ (U h ∉ O → j h / U h ∈ O ∧
    Reduces O ((j h/δ (j h))*δ (U h)/U h) 1)

theorem same0d (r : Remaining) (rows : FieldRows h r)
    (alg : IsAlgebraic ℂ (k h)) (co : ConstantsIn O)
    (pr : Principal0b h O co) (pf : Profile0c h O) : Same0d h O := by
  obtain ⟨c,_,_,_,q⟩ := pr
  by_cases reg : U h ∈ O
  · exact ⟨by rw [div_eq_mul_inv];exact O.toSubring.mul_mem reg (as_member c.sm), fun out => (out reg).elim⟩
  obtain ⟨l,rl,_,_,rv,rz,same,solve⟩ := pf.2 reg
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
  have nu : U h ≠ 0 := fun e => reg (e.symm ▸ O.zero_mem)
  obtain ⟨u',one,_,tiny⟩ := pole_inverse reg
  have su : Reduces O (U h)⁻¹ 0 := ⟨u',eq_inv_of_mul_eq_one_left one,tiny⟩
  have a := co.specialize (m.a:ℂ)
  have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nw : W h ≠ 0 := by rw [shear h];exact mul_ne_zero (a.nonzero na) c.nj
  have sw : Reduces O (W h)⁻¹ 0 := by
    rw [shear h,mul_inv]
    simpa only [mul_zero] using (a.inv na).mul c.sm
  have bq : Reduces O (U h/(W h)^2) 0 := by
    rw [shear h,mul_pow,mul_comm ((algebraMap ℂ K (m.a:ℂ))^2),div_mul_eq_div_div]
    simpa only [zero_div] using q.div (a.pow 2) (pow_ne_zero 2 na)
  have mk := as_member rk
  have low := tailSmall0d 
    (m0W0d h r co mk)
    (m1W0d h r co mk)
    (m2W0d h r co mk)
    (m3W0d h r co mk)
    (m4W0d h r co mk)
    (m5W0d h r co mk)
    (m6W0d h r co mk)
    (m7W0d h r co mk)
    (m8W0d h r co mk)
    (m9W0d h r co mk) nw nu sw su bq rv rz
  have idn := physical0d h r rows dk
  dsimp only at idn
  have eq := eq_neg_of_add_eq_zero_left idn
  have main := low.neg
  rw [neg_zero,← neg_div,← eq] at main
  have top := lead0d co rk nk nw nu rv rz main
  have pair := solve top
  rw [same.mpr pair] at rl
  exact ⟨pair.1,fun _ => ⟨pair.2,rl⟩⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessW0d (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        ∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O → Principal0b h O co ∧ Profile0c h O ∧ Same0d h O) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg _ co pole => by
      have pr := principal0b h r rows l2 f rank alg co pole
      have pf := profile0c h l2 f rank co pole pr
      exact ⟨pr,pf,same0d h r rows alg co pr pf⟩⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration
