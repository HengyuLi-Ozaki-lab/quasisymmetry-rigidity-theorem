import ReadLift0af
import ReadH00af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i : K} {ν : ℚ} {ι : ResidueField O}

theorem Weak.lower (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (M : ℕ) (em : M=0 ∨ M=2)
    (van : M=2 → ShearGd.Z h i∈O) (sma : M=2 → Reduces O (Vt h i/e) 0) :
    Vt h i/(e*k h^M)∈O := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  by_contra bad
  have nv : Vt h i≠0 := by
    intro hz; rw [hz,zero_div] at bad;exact bad O.zero_mem
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have sm : Reduces O (e*k h^M/Vt h i) 0 :=
    (Time0s.small_iff (div_ne_zero (mul_ne_zero f.ne (pow_ne_zero M nk)) nv)).mpr (by rwa [inv_div])
  obtain ⟨d,lo,hi,nd,rate⟩ := f.highRate M em sma nv sm
  have eq := readLift r f nv rate (topLift r rows f M em van nv sm)
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ni : ι≠0 := by
    intro hi
    have p := f.sqi
    rw [hi] at p
    norm_num at p
  have nz : ((d+1:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by simpa only [sub_neg_eq_add] using (sub_ne_zero.mpr nd))
  have np : ((d+2*ν+2:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by linarith [f.pos])
  push_cast at nz np
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) ni)
    (Rat.cast_ne_zero.mpr f.pos.ne')) nz) np eq

theorem Weak.small (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι) :
    Reduces O (Vt h i/e) 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have van : (0:ℕ)=2 → ShearGd.Z h i∈O := by intro h;contradiction
  have bm := f.lower r rows 0 (.inl rfl) van (by intro h;contradiction)
  obtain ⟨v,hv⟩ : ∃ v, Reduces O (Vt h i/(e*k h^0)) v := ⟨_,Reduces.self (⟨_,bm⟩:O)⟩
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nv : (ν:ResidueField O)≠0 := Rat.cast_ne_zero.mpr f.pos.ne'
  have nt : ((2*ν-1:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by linarith [f.lt])
  push_cast at nt
  have hh := readH0 r rows f van hv
  unfold coreH0 at hh
  have eq : v=0 := by
    by_contra bad
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) bad)
      nv) nt hh
  rw [eq,pow_zero,mul_one] at hv
  exact hv

theorem Weak.station (f : Weak h O e i ν ι) (sv : Reduces O (Vt h i/e) 0) :
    ShearGd.Z h i∈O := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  by_contra out
  let Z := ShearGd.Z h i
  have nz : Z≠0 := fun v => out (by change Z∈O;rw [v];exact O.zero_mem)
  have iz : Reduces O Z⁻¹ 0 := (Time0s.small_iff (inv_ne_zero nz)).mpr (by rwa [inv_inv])
  have mz : Z∈intrinsic h := by
    have mw : W h∈intrinsic h := by rw [shear];exact mul_mem ((intrinsic h).algebraMap_mem _) (intrinsic_jets h 0).2
    have ma : A h∈intrinsic h := div_mem ((intrinsic h).algebraMap_mem _) (pow_mem (intrinsic_jets h 0).1 2)
    exact add_mem mw (mul_mem f.mi ma)
  have vv : Vt h i∈O := by
    have q := O.toSubring.mul_mem (as_member sv) (as_member f.te)
    rwa [div_mul_cancel₀ _ f.ne] at q
  have m2 : (2:K)∈O := by simpa only [map_ofNat] using f.co (2:ℂ)
  have hq : q68 h∈O := O.toSubring.mul_mem (f.co _) (f.co _)
  have small : Reduces O (e*δ Z⁻¹/Z⁻¹) 0 := by
    have t := smulW1f f.te (O.toSubring.mul_mem hq (as_member iz))
    have u := smulW1f f.se (O.toSubring.mul_mem
      (O.toSubring.mul_mem (O.toSubring.mul_mem m2 (show realInclusion m.a∈O from f.co _)) vv)
      (as_member iz))
    have d : δ Z= -Z^2-q68 h-2*A h*Vt h i := f.dZ
    have zz : Reduces O (e*Z) 0 := f.zz
    convert saddW1f (saddW1f zz t) u using 1
    rw [Derivation.leibniz_inv,smul_eq_mul,d]
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    unfold A
    field_simp
    ring
  have p := f.strict _ (inv_mem mz) (inv_ne_zero nz) iz _ small
  exact nonzeroIW1i p neg_zero

end QSR.Integration.Ord.AxisField.Lower.Small0af
