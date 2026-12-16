import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {z Z p E y S T : K} {n : ResidueField O}
theorem initial (co : ConstantsIn O) (g : Tangent69 h O η) (nz : n≠0)
    (hz : Reduces O z n) (mz : z∈intrinsic h) (my : y∈intrinsic h)
    (hp : Near O η p (-2)) (hy : Near O η y 0)
    (hs : (E-4*z)/η∈O) (hm : eqM2g p z E (η*δ z)/η∈O)
    (id : S*T=Z*E) (hZ : Z∈O) :
    Near O η (η*δ z) (z*(2-z)) ∧
    Near O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ∧
    Near O η (η*δ y) 0 ∧
    Near O η Z (S*T/(4*z)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have k := Near.nat O η
  have l := Near.same η (as_member hz)
  have f : Reduces O 4 4 := by simpa using num O 4
  have u := as_member (f.inv (by norm_num))
  have w := as_member ((f.mul hz).inv (mul_ne_zero (by norm_num) nz))
  have a : Near O η (η*δ z) (z*(2-z)) := by
    apply Near.ofErr g (l.mul ((k 2).sub l)).base
    convert O.toSubring.mul_mem u (O.toSubring.add_mem hm (O.toSubring.mul_mem hs hp.term)) using 1
    unfold eqM2g
    ring
  have b := a.der g (mul_mem g.inside (intrinsic_stable h _ mz))
    (mul_mem mz (sub_mem (ofNat_mem _ 2) mz))
  have c := hy.der g my (zero_mem _)
  rw [map_zero,mul_zero] at c
  refine ⟨a,?_,c,?_⟩
  · have e : η*δ (z*(2-z))=(2-2*z)*(η*δ z) := by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,Fast.derivative_numeral δ 2]
      ring
    rw [e] at b
    have v := ((k 2).sub ((k 2).mul l)).mul a
    have d : Near O η ((2-2*z)*(η*δ z)) ((2-2*z)*(z*(2-z))) := by simpa using v
    refine ⟨b.term,d.base,?_⟩
    convert O.toSubring.add_mem b.err d.err using 1
    ring
  · have iz := hz.nonzero nz
    rw [id]
    have y₀ := O.toSubring.mul_mem (O.toSubring.mul_mem (as_member g.tiny) hs) O.one_mem
    rw [mul_one,mul_div_cancel₀ _ g.ne] at y₀
    have u₀ := O.toSubring.add_mem y₀ (as_member (f.mul hz))
    rw [sub_add_cancel] at u₀
    refine ⟨hZ,by rw [div_eq_mul_inv];exact O.toSubring.mul_mem (O.toSubring.mul_mem hZ u₀) w,?_⟩
    convert O.toSubring.mul_mem (O.toSubring.neg_mem hZ) (O.toSubring.mul_mem hs w) using 1
    rw [show Z-Z*E/(4*z) = -Z*(E-4*z)/(4*z) by field_simp;ring]
    ring

end QSR.Integration.Ord.AxisField.Lower.OrderAO
