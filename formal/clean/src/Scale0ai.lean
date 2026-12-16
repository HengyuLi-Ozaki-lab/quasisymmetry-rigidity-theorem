import Locus0ah

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t

noncomputable def Q (h : Ready u m) (i : K) := Vt h i / k h^2

theorem Rotation.mq (g : Rotation h i) : Q h i∈intrinsic h :=
  div_mem g.mv (pow_mem (intrinsic_jets h 0).1 2)
theorem Rotation.mz (g : Rotation h i) : ShearGd.Z h i∈intrinsic h := by
  have mk := (intrinsic_jets h 0).1
  have mw : W h∈intrinsic h := by rw [shear];exact mul_mem ((intrinsic h).algebraMap_mem _) (intrinsic_jets h 0).2
  have ma : A h∈intrinsic h := div_mem ((intrinsic h).algebraMap_mem _) (pow_mem mk 2)
  exact add_mem mw (mul_mem g.mi ma)

theorem Rotation.der (g : Rotation h i) :
    δ (ShearGd.Z h i)= -(ShearGd.Z h i)^2-q68 h-2*realInclusion m.a*Q h i := by
  rw [g.dZ,Q,A]
  ring

theorem Locus.mk_strip (g : Locus h O e i ι ξ J d v)
    (mt : t∈intrinsic h) (nt : t≠0)
    (dt : Reduces O (e*δ t/t) D) (ct : Reduces O (Q h i/t) C)
    (et : Reduces O (e^n/t) T) :
    Strip h O e i (e^2*t) n ι ξ T J d v C D := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := g.ne
  have eq : scaler (k h) e (e^2*t)=(k h^2*t)⁻¹ := by
    unfold scaler
    rw [zpow_neg_one,show k h^(-2:ℤ)=(k h^2)⁻¹ by rw [zpow_neg,zpow_ofNat],
      show e^(2:ℤ)=e^2 from zpow_natCast _ 2]
    field_simp;ring
  refine ⟨g,mul_ne_zero (pow_ne_zero 2 ne) nt,mul_mem (pow_mem g.me 2) mt,?_,?_,?_⟩
  · rw [pow_add,mul_div_mul_left _ _ (pow_ne_zero 2 ne)]
    exact et
  · have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
    rw [eq]
    convert ((two.mul g.rx).add dt).neg using 1
    · rw [Derivation.leibniz_inv,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
        show δ (k h^2)=2*X h*k h^2 from du h]
      field_simp
      ring
    · ring
  rw [eq]
  convert ct using 1
  unfold Q
  field_simp

theorem Locus.static0 (g : Locus h O e i ι ξ J d v) (cq : Reduces O (Q h i) C) :
    Strip h O e i (e^2*1) 0 ι ξ 1 J d v C 0 := by
  refine g.mk_strip (one_mem _) one_ne_zero ?_ ?_ ?_
  · rw [Derivation.map_one_eq_zero,mul_zero,zero_div]
    exact Reduces.zero O
  · rwa [div_one]
  rw [pow_zero,div_one];exact Reduces.one O

theorem Locus.static1 (g : Locus h O e i ι ξ J d v) (cq : Reduces O (Q h i/e) C) :
    Strip h O e i (e^2*e) 1 ι ξ 1 J d v C (-J) := by
  refine g.mk_strip g.me g.ne ?_ cq ?_
  · rw [mul_div_cancel_left₀ _ g.ne];exact g.re
  rw [pow_one,div_self g.ne];exact Reduces.one O

theorem Locus.high (g : Locus h O e i ι ξ J d v)
    (bad : Q h i/e^n∉O) :
    ∃ D, Reduces O (e*δ (Q h i)/Q h i) D ∧
      Strip h O e i (e^2*Q h i) n ι ξ 0 J d v 1 D := by
  have nq : Q h i≠0 := by intro eq;rw [eq,zero_div] at bad;exact bad O.zero_mem
  obtain ⟨D,hd⟩ : ∃ D, Reduces O (e*δ (Q h i)/Q h i) D :=
    ⟨_,Reduces.self (⟨_,g.lg _ g.mq⟩:O)⟩
  refine ⟨D,hd,g.mk_strip g.mq nq hd ?_ ?_⟩
  · rw [div_self nq];exact Reduces.one O
  exact (small_iff (div_ne_zero (pow_ne_zero _ g.ne) nq)).mpr (by rwa [inv_div])

theorem Locus.wide (g : Locus h O e i ι 0 J d v) (cq : Reduces O (e^2*Q h i) C) :
    Strip h O e i 1 0 ι 0 0 J d v C (2*J) := by
  have ne := g.ne
  have t := g.mk_strip (n:=0) (C:=C) (T:=0) (D:=2*J)
    (inv_mem (pow_mem g.me 2)) (inv_ne_zero (pow_ne_zero 2 ne))
  rw [mul_inv_cancel₀ (pow_ne_zero 2 ne)] at t
  refine t ?_ ?_ ?_
  · have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
    convert (two.mul g.re).neg using 1
    · rw [Derivation.leibniz_inv,smul_eq_mul,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
      field_simp
      ring
    · ring
  · rwa [div_inv_eq_mul,mul_comm]
  rw [pow_zero,div_inv_eq_mul,one_mul]
  simpa only [zero_pow (by decide : 2≠0)] using g.te.pow 2

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
