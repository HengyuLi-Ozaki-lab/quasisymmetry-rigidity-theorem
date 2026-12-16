import FinalStrong2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {p t w H A : ResidueField O}

theorem restore2k {x y : ResidueField O} (g : Tangent69 h O η)
    (de : Reduces O (δ η) (-p)) (a : Pair74 h O η η⁻¹ x y) :
    Pair74 h O η 1 x (y+p*x) := by
  obtain ⟨z,mz,rz,dz⟩ := a
  refine ⟨η⁻¹*z,mul_mem (inv_mem g.inside) mz,by rw [one_mul];exact rz,?_⟩
  have f := dz.sub (de.mul rz)
  rw [neg_mul,sub_neg_eq_add] at f
  convert f using 1
  rw [one_mul,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul]
  have n := g.ne
  field_simp
  <;> ring

theorem integrate2k (co : ConstantsIn O) (np : p≠ -2)
    (dp : Pair74 h O η 1 p (-p*(p+2))) (dt : Pair74 h O η 1 t (t*(2-p)))
    (dw : Pair74 h O η 1 w 0) (da : Pair74 h O η 1 A (2*(p-2)*A))
    (dh : Pair74 h O η 1 H (-p*H+4*A*(p^3-8*p^2-12*p+16)-10*p*w+2*t)) :
    Pair74 h O η 1 ((H-t-4*A*(p^2-4)+10*w)/(p+2)) 0 ∧
    Pair74 h O η 1 (t*p/(p+2)^2) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := dp.add (num2g (h:=h) (η:=η) co 2)
  simp only [Nat.cast_ofNat,add_zero] at u
  have nz : p+2≠0 := fun e => np (eq_neg_of_add_eq_zero_left e)
  have s := subW1e (dp.times dp) (num2g (h:=h) (η:=η) co 4)
  have d := (subW1e (subW1e dh dt) ((da.num 4).times s)).add (dw.num 10)
  simp only [Nat.cast_ofNat,←pow_two] at d
  constructor
  · have a := divW1e d u nz
    convert a using 1 <;> field_simp <;> ring
  · have b := divW1e (dt.times dp) (u.times u) (mul_ne_zero nz nz)
    convert b using 1 <;> field_simp <;> ring <;> simp

end QSR.Integration.Ord.AxisField.Lower
