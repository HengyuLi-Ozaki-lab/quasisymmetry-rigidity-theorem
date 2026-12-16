import Finite0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}

theorem pole_shear (co : ConstantsIn O) (out : k h∉O) (ip : P h∈O) :
    Reduces O (q68 h + W h^2) 0 ∧ W h∈O := by
  obtain ⟨s,one,_,small⟩ := pole_inverse out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
  have sa := as_member (co.specialize (m.a:ℂ))
  have su : Reduces O (U₀ h)⁻¹ 0 := by
    have su := sk.pow 2
    rw [inv_pow,zero_pow (by decide : 2≠0)] at su
    exact su
  have ia := O.toSubring.mul_mem (O.pow_mem sa 2) (as_member su)
  have v := smulW1f su (O.toSubring.sub_mem ip ia)
  have n : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  change Reduces O ((U₀ h)⁻¹*(P h-(realInclusion m.a)^2*(U₀ h)⁻¹)) 0 at v
  rw [P_expand,div_eq_mul_inv,add_sub_cancel_right,inv_mul_cancel_left₀ n] at v
  refine ⟨v,square ?_⟩
  have iw := O.toSubring.sub_mem (as_member v) (c_mem h co)
  rw [add_sub_cancel_left] at iw
  exact iw

theorem pole_tangent {r : Remaining} (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (out : k h∉O) (ip : P h∈O) : X h∈O := by
  by_contra bad
  obtain ⟨sv,mw⟩ := pole_shear co out ip
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨_,head⟩ := common_checkedT1 r rows PackT.expansionFastT1 QSR.Integration.closedY O R mv ok
  obtain ⟨w,rw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
  have eq := head co w rw
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nb := (map_ne_zero (putConstant co)).mpr
    (Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne'))
  have rc := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have zero := (rc.add (rw.pow 2)).unique sv
  rw [map_mul] at eq
  apply mul_ne_zero na nb
  linear_combination 2*zero - eq

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
