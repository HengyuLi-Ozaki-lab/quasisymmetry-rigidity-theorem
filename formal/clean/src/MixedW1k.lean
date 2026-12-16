import ReadHW1k
import FlightW1k
import ElimW1k
import ObserveW1k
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

theorem mixedW1k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (lg : LogW1e h O η) (me : η∈intrinsic h) (ne : η≠0)
    (st : Reduces O (k h)⁻¹ 0) (se : Reduces O η 0)
    {w : ResidueField O} (hw : Reduces O (W h) w) (dw : Reduces O (η*δ (W h)) (-2))
    (hx : Reduces O (η*X h) x)
    (vz : Reduces O ((k h)⁻¹^2*η*V76 h) (-2))
    (vt : Reduces O ((k h)⁻¹^2*η*η*δ (V76 h)) (-2*y))
    (vq : Reduces O ((k h)⁻¹^2*η*η^2*δ (δ (V76 h))) (-4*x*y+2*y^2))
    {l : K} (nl : l≠0) {b e : ResidueField O}
    (lt : Reduces O ((k h)⁻¹^4/l) b) (le : Reduces O (η/l) e) (nz : e≠0 ∨ b≠0) :
    x=0 ∧ y=0 ∧ e=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨de,dx,dy,hd,hf,hj,vr⟩ := flightW1k r rows co lg me ne st se (as_member hw) hx vz vt vq
  have hr := hW1k r rows co st se lg hw nl lt le vz vt vq vr hx hd hf hj
  let a := putConstant co (m.a:ℂ)
  let c := 2*a^2*b
  have obs : obs0W1k x y e (w*e) c=0 := by
    unfold obs0W1k c a
    unfold fastW1k at hr
    linear_combination hr/48
  have cn : e≠0 ∨ c≠0 := nz.imp_right fun n => mul_ne_zero
    (mul_ne_zero two_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))) n
  have dA : Pair74 h O η l⁻¹ e ((2*x-y)*e) := by
    rw [div_eq_inv_mul] at le
    exact ⟨_,me,le,by convert de.mul le using 1;ring⟩
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have pw : Pair74 h O η 1 w (-2) :=
    ⟨_,low (first_coords h).2.1,by rw [one_mul];exact hw,by rw [one_mul];exact dw⟩
  have dB : Pair74 h O η l⁻¹ (w*e) ((2*x-y)*(w*e)-2*e) := by
    convert pw.times dA using 1
    ring
  have t4 : Reduces O (4:K) 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have db : Pair74 h O η l⁻¹ b (-4*x*b) := by
    rw [div_eq_inv_mul] at lt
    have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
    refine ⟨_,pow_mem (inv_mem mk) 4,lt,?_⟩
    convert (t4.neg.mul hx).mul lt using 1
    simp only [Derivation.leibniz_pow,Derivation.leibniz_inv,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_ofNat,X,div_eq_mul_inv]
    ring
  have dC : Pair74 h O η l⁻¹ c (-4*x*c) := by
    have cp := Pair74.cst (h:=h) (η:=η) co (2*(m.a:ℂ)^2)
    rw [map_mul,map_ofNat,map_pow] at cp
    unfold c a
    convert cp.times db using 1
    ring
  have u := obsNext0W1k co lg dx dy dA dB dC obs
  have v := obsNext1W1k co lg dx dy dA dB dC u
  exact ruleW1k cn obs u v (obsNext2W1k co lg dx dy dA dB dC v)

end QSR.Integration.Ord.AxisField.Lower
