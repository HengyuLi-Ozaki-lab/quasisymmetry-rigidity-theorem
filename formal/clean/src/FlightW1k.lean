import ReadGW1k
import StepW1k
import XQW1k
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

variable {x y z D : ResidueField O} {γ v : K}

theorem flightW1k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (lg : LogW1e h O η) (me : η∈intrinsic h) (ne : η≠0)
    (st : Reduces O (k h)⁻¹ 0) (se : Reduces O η 0)
    (hw : W h∈O) (hx : Reduces O (η*X h) x)
    (vz : Reduces O ((k h)⁻¹^2*η*V76 h) (-2))
    (vt : Reduces O ((k h)⁻¹^2*η*η*δ (V76 h)) (-2*y))
    (vq : Reduces O ((k h)⁻¹^2*η*η^2*δ (δ (V76 h))) (-4*x*y+2*y^2)) :
    Reduces O (δ η) (2*x-y) ∧
    Pair74 h O η 1 x (6*x^2-7*x*y+8*y^2) ∧ Pair74 h O η 1 y (4*x*y-3*y^2) ∧
    Reduces O (η^2*δ (X h)) (4*x^2-6*x*y+8*y^2) ∧
    Reduces O (η^3*δ (δ (X h))) (32*x^3-84*x^2*y+144*x*y^2-80*y^3) ∧
    Reduces O (η^4*δ (δ (δ (X h)))) (24*(16*x^4-59*x^3*y+129*x^2*y^2-136*x*y^3+68*y^4)) ∧
    Reduces O ((k h)⁻¹^2*η*η^3*δ (δ (δ (V76 h)))) (-2*y*(12*x^2-18*x*y+19*y^2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨dg,de⟩ := logW1k co lg me ne hx vz vt
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let b := (k h)⁻¹^2*η
  have mb : b∈intrinsic h := mul_mem (pow_mem (inv_mem (intrinsic_jets h 0).1) _) me
  have nb : b≠0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero nk)) ne
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have di : η^2*δ (X h)∈O := by
    simpa only [pow_one,←sq] using multW1i h lg mx (as_member hx) 1
  have hd := Reduces.self (⟨_,di⟩:O)
  rw [gW1k r rows co st se lg hw vz vt hx hd] at hd
  change Reduces O (η^2*δ (X h)) _ at hd
  have dr : Reduces O (η*δ η/η) (2*x-y) := by rw [mul_div_cancel_left₀ _ ne];exact de
  have dx : Pair74 h O η 1 x (6*x^2-7*x*y+8*y^2) := by
    have dd := hd
    rw [sq η] at dd
    convert productW1k me ne mx dr hx dd using 1
    ring
  have d1 := stepW1k ne nb dg de
  have m1 := mul_mem mb me
  have n1 := mul_ne_zero nb ne
  have mv : V76 h∈intrinsic h := vmemW1i
  have mv1 := intrinsic_stable h _ mv
  have dy : Pair74 h O η 1 y (4*x*y-3*y^2) := by
    have q := vq
    rw [sq η,←mul_assoc ((k h)⁻¹^2*η) η η] at q
    have t := productW1k m1 n1 mv1 d1 vt q
    have c := Pair74.cst (h:=h) (η:=η) co (-(2:ℂ)⁻¹)
    rw [map_neg,map_inv₀,map_ofNat] at c
    convert c.times t using 1 <;> ring
  obtain ⟨dD,dF,dQ⟩ := xqW1k dx dy
  have m2 := mul_mem me me
  have n2 := mul_ne_zero ne ne
  have dd := hd
  rw [sq η] at dd
  have ds := stepW1k ne ne dr de
  have f := recoverW1k lg m2 n2 (intrinsic_stable h _ mx) ds dd dD
  have ff : Reduces O (η*η*η*δ (δ (X h))) (32*x^3-84*x^2*y+144*x*y^2-80*y^3) := by
    convert f using 1;ring
  have j := recoverW1k lg (mul_mem m2 me) (mul_ne_zero n2 ne)
    (intrinsic_stable h _ (intrinsic_stable h _ mx)) (stepW1k ne n2 ds de) ff dF
  rw [sq η,←mul_assoc ((k h)⁻¹^2*η) η η] at vq
  have v := recoverW1k lg (mul_mem m1 me) (mul_ne_zero n1 ne) (intrinsic_stable h _ mv1)
    (stepW1k ne n1 d1 de) vq dQ
  exact ⟨de,dx,dy,hd,by convert ff using 1;ring,by convert j using 1 <;> ring,
    by convert v using 1 <;> ring⟩

end QSR.Integration.Ord.AxisField.Lower
