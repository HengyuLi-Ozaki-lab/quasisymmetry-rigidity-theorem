import FinalW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {η : K}

theorem noUnit0i (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) {w v : ResidueField O} (hw : Reduces O (W h) w)
    (hu : Reduces O (U h) v) (nv : v≠0)
    (g : Tangent69 h O η) (all : Still75 h O η) (p : η * X h = 1)
    (sl : SlopesW1g h O η) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have du := all _ (ll (first_coords h).2.2.1) (as_member hu)
  have bounded : η / (k h)⁻¹^2 ∈ O := by
    by_contra pole
    obtain ⟨z,one,_,t⟩ := pole_inverse pole
    have i := eq_inv_of_mul_eq_one_left one
    rw [inv_div] at i
    have sm : Reduces O ((k h)⁻¹^2/η) 0 := ⟨z,i,t⟩
    have slow := system72 h r rows co st g hw hu nv sm
    obtain ⟨x,y,d,e,hx,hy,hd,he,_,de,ee⟩ := slow
    have hx1 : Reduces O (η*X h) 1 := by rw [p];exact Reduces.one O
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have y2 : Reduces O (η*y68 h) 2 := by
      rw [y68,mul_add,← mul_div_assoc,mul_left_comm η 2,p,mul_one,div_eq_mul_inv]
      simpa only [zero_mul,zero_add] using (du.mul (hu.inv nv)).add two
    have mu := ll (first_coords h).2.2.1
    have mx := ll (first_coords h).2.2.2
    have my : y68 h ∈ intrinsic h :=
      add_mem (div_mem (intrinsic_stable h _ mu) mu) (mul_mem (natCast_mem (intrinsic h) 2) mx)
    have tiny := hy.sub (two.mul hx)
    rw [hy.unique y2,hx.unique hx1,show (2:ResidueField O)-2*1=0 by ring] at tiny
    have dz := all _ (sub_mem (mul_mem g.inside my)
      (mul_mem (natCast_mem (intrinsic h) 2) (mul_mem g.inside mx))) (as_member tiny)
    have da := g.log η g.inside
    rw [mul_div_cancel_left₀ _ g.ne] at da
    have h0 := dz.sub ((Reduces.self (⟨_,da⟩:O)).mul tiny)
    have der : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
    have aux : η*δ (η*y68 h-2*(η*X h))-δ η*(η*y68 h-2*(η*X h)) =
        η^2*δ (y68 h) - 2*(η^2*δ (X h)) := by
      simp only [map_sub,Derivation.leibniz,smul_eq_mul,der]
      ring
    rw [mul_zero,sub_zero] at h0
    change Reduces O (η*δ (η*y68 h-2*(η*X h))-δ η*(η*y68 h-2*(η*X h))) 0 at h0
    rw [aux] at h0
    have d0 := (he.sub (two.mul hd)).unique h0
    rw [de,ee,hy.unique y2,hx.unique hx1] at d0
    norm_num at d0
  let b := residue O (⟨_,bounded⟩:O)
  have hb : Reduces O (η / (k h)⁻¹^2) b := Reduces.self (⟨_,bounded⟩:O)
  have nb : b≠0 := by
    intro e
    rw [e] at hb
    have q := (vertical71 h r rows co st g hw hu hb).1
    rw [p] at q
    exact zero_ne_one (q.unique (Reduces.one O))
  obtain ⟨d,q⟩ := null75 h r rows co st g hw hu nv hb nb all p du
  exact exclude76 h r rows co st hw hu g hb ⟨nb,p,all,d,q,sl⟩

end QSR.Integration.Ord.AxisField.Lower
