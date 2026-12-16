import Physical76
import Vrates76
import Defect76
import Elim76
import Evaluate76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem exclude76 (rows : FieldRows h r)
    {w v b : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (hb : Reduces O (η / (k h)⁻¹^2) b)
    (fix : FrozenRate75 h O co η b v) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨C,rel,_,mf,sm⟩ := lifts76 h co st hw hu hb g fix
  let c := putConstant co C
  let a := putConstant co (m.a:ℂ)
  have rc : Reduces O (algebraMap ℂ K C) c := co.specialize C
  have ra : Reduces O (realInclusion m.a) a := co.specialize (m.a:ℂ)
  have re : c^2 = -4*a^2 := by
    simpa only [map_pow,map_neg,map_mul,map_ofNat] using congrArg (putConstant co) rel
  have rk : (algebraMap ℂ K C)^2 = -4*(realInclusion m.a)^2 := by
    simpa only [map_pow,map_neg,map_mul,map_ofNat] using congrArg (algebraMap ℂ K) rel
  have na : a ≠ 0 := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nc : c ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at re
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 na) re.symm
  have hj := hb
  rw [inv_pow,div_inv_eq_mul] at hj
  obtain ⟨hx,hd,hf,hg⟩ := xrates76 h co g fix
  obtain ⟨hv,hp,hq,hr⟩ := vrates76 h co g fix C mf sm
  obtain ⟨df,dg,dh⟩ := df76 h C
  obtain ⟨rp,rh⟩ := physical76 h r rows co st hw hu g hb fix.1
  have ps := ps_red76 ra hw hj hx hd hf hv hp
  have first (s : K) {u z l n : ResidueField O} (rs : Reduces O s u)
      (fz : Reduces O (s*F76 h C) z)
      (fl : Reduces O (s*(η*δ (F76 h C))) l)
      (fn : Reduces O (s*(η^2*δ (δ (F76 h C)))) n) :
      mix76 c 1 2 8 c (2*c) z l n + u*ps76 a w b 1 2 8 c (2*c) = 0 := by
    have p := rs.mul rp
    rw [scaleP76 _ _ _ _ _ _ _ _ _ _ _ _ rk,mul_zero] at p
    rw [df] at fl
    rw [dg] at fn
    exact ((mix_red76 rc hx hd hf hv hp fz fl fn).add (rs.mul ps)).unique p
  rcases defects76 h co g fix mf with ⟨z,fz,fl,fn,ft⟩|⟨y,nz,tiny,rl,rn,ny⟩
  · have p := first 1 (Reduces.one O) (by rw [one_mul];exact fz : Reduces O (1*F76 h C) z)
      (by rw [one_mul];exact fl : Reduces O (1*(η*δ (F76 h C))) 0)
      (by rw [one_mul];exact fn : Reduces O (1*(η^2*δ (δ (F76 h C)))) 0)
    rw [one_mul] at p
    rw [scaleH76 _ _ (algebraMap ℂ K C)] at rh
    rw [df] at fl
    rw [dg] at fn
    rw [dh] at ft
    have q := ((hh_red76 ra hx hd hf hg fz fl fn ft).add
      (hs_red76 ra hw hj hx hd hf hv hp hq hr)).unique rh
    exact no_integral76 a c b w z na nc fix.1 re p q
  · have fz : Reduces O ((F76 h C)⁻¹*F76 h C) 1 := by
      rw [inv_mul_cancel₀ nz];exact Reduces.one O
    rw [div_eq_inv_mul] at rl rn
    have p := first _ tiny fz rl rn
    rw [zero_mul,add_zero] at p
    exact no_pole76 c y nc ny p

end QSR.Integration.Ord.AxisField.Lower
