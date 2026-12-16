import Final0ac
import PullGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem r3 {D : Type} [Field D] (d : D) : rf d 3=(d+2)*((d+1)*d) := by
  change (d+((2:ℕ):D))*rf d 2=(d+2)*((d+1)*d)
  rw [r2,Nat.cast_ofNat]

theorem r4 {D : Type} [Field D] (d : D) : rf d 4=(d+3)*((d+2)*((d+1)*d)) := by
  change (d+((3:ℕ):D))*rf d 3=(d+3)*((d+2)*((d+1)*d))
  rw [r3,Nat.cast_ofNat]

theorem Weak.speed (f : Weak h O e i ν ι) (M : ℕ) (em : M=0 ∨ M=2) :
    Reduces O (e*δ (e*k h^M)/(e*k h^M)) (-1-(M:ResidueField O)*ν) := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have ne := f.ne
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rcases em with rfl|rfl
  · rw [pow_zero,mul_one,mul_div_cancel_left₀ _ ne,Nat.cast_zero,zero_mul,sub_zero]
    exact f.de
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have dk : δ (k h)=k h*X h := by unfold X;field_simp
  rw [Nat.cast_ofNat,sub_eq_add_neg,←mul_neg]
  convert f.de.add (two.mul f.hx) using 1
  rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    nsmul_eq_mul,dk,Nat.cast_ofNat]
  field_simp
  ring

theorem Weak.readScale (f : Weak h O e i ν ι) (M : ℕ) (em : M=0 ∨ M=2)
    {v : ResidueField O} (hv : Reduces O (Vt h i/(e*k h^M)) v) :
    ReadAt h O e (e*k h^M)⁻¹ (Vt h i) (-1-(M:ResidueField O)*ν) v := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  refine ⟨inv_mem (mul_mem f.me (pow_mem (intrinsic_jets h 0).1 M)),
    inv_ne_zero (mul_ne_zero ne (pow_ne_zero M nk)),f.mv,?_,by rwa [mul_comm,←div_eq_mul_inv]⟩
  convert (f.speed M em).neg using 1
  rw [Derivation.leibniz_inv,smul_eq_mul]
  field_simp
  ring

theorem Weak.highRate (f : Weak h O e i ν ι) (M : ℕ) (em : M=0 ∨ M=2)
    (nv : Vt h i≠0) (sm : Reduces O (e*k h^M/Vt h i) 0) :
    ∃ d : ℚ, -2<d ∧ d<1 ∧ ReadAt h O e (Vt h i)⁻¹ (Vt h i) (d:ResidueField O) 1 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have ne := f.ne
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (e*δ (Vt h i)/Vt h i) v :=
    ⟨_,Reduces.self (⟨_,f.lg _ f.mv⟩:O)⟩
  have rt : ReadAt h O e (Vt h i)⁻¹ (Vt h i) v 1 := by
    refine ⟨inv_mem f.mv,inv_ne_zero nv,f.mv,?_,by rw [inv_mul_cancel₀ nv];exact Reduces.one O⟩
    convert rv.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  have left : PosIW1i (1-v) := by
    have ds : Reduces O (e*δ (e*Vt h i)/(e*Vt h i)) (-1+v) := by
      convert f.de.add rv using 1
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    rw [show 1-v= -(-1+v) by ring]
    exact f.strict _ (mul_mem f.me f.mv) (mul_ne_zero ne nv) f.vv _ ds
  have right : PosIW1i (1+(M:ResidueField O)*ν+v) := by
    have ds : Reduces O (e*δ (e*k h^M/Vt h i)/(e*k h^M/Vt h i)) (-1-(M:ResidueField O)*ν-v) := by
      convert (f.speed M em).sub rv using 1
      rw [div_eq_mul_inv (e*k h^M) (Vt h i),Derivation.leibniz,smul_eq_mul,
        smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring
    rw [show 1+(M:ResidueField O)*ν+v= -(-1-(M:ResidueField O)*ν-v) by ring]
    exact f.strict _ (div_mem (mul_mem f.me (pow_mem (intrinsic_jets h 0).1 M)) f.mv)
      (div_ne_zero (mul_ne_zero ne (pow_ne_zero M nk)) nv) sm _ ds
  obtain ⟨p,hp,ep⟩ := left
  obtain ⟨q,hq,eq⟩ := right
  have vp : v=((1-p:ℚ):ResidueField O) := by push_cast;linear_combination -ep
  have rel : 1+(M:ℚ)*ν+(1-p)=q := by
    by_contra n
    apply (Rat.cast_ne_zero.mpr (sub_ne_zero.mpr n) : ((1+(M:ℚ)*ν+(1-p)-q:ℚ):ResidueField O)≠0)
    rw [vp] at eq
    push_cast at eq ⊢
    exact sub_eq_zero.mpr eq
  refine ⟨1-p,?_,by linarith,by rw [←vp];exact rt⟩
  rcases em with rfl|rfl <;> norm_num at rel <;> linarith [f.lt]

theorem indicial {d ν : ℚ} (lo : -2<d) (hi : d<1) (nv : 0<ν) (hv : ν<1/2) :
     2*d^3-4*d^2*ν+17*d^2-2*d*ν+14*d+42*ν-69 < 0 := by
  have upper : 2*d^3 ≤ 2*d^2 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hi.le)]
  by_cases cut : d ≤ -1
  · have cube : 2*d^3 ≤ -2*d^2 := by
      nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr cut)]
    have nonpos : -4*d^2*ν-2*d*ν ≤ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ 4*d^2+2*d by nlinarith) nv.le]
    nlinarith
  have nonpos : -4*d^2*ν ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg d) nv.le]
  have cross : -2*d*ν ≤ 1 := by nlinarith
  nlinarith

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
