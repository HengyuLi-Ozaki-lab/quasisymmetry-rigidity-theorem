import Regular0x
import P0x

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


theorem scaled (d : Time0u.Base h O co w) (rx : Reduces O (X h) x)
    (rt : Reduces O (torque h/k h) t)
    (q : x=w ∨ 2*x=w ∨ 16*x=7*w ∨ 3*x=2*w) :
    ∃ p, Reduces O (P h/k h) p ∧ (x-2*w)*p=4*putConstant co (m.a:ℂ)*w*t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mp : P h/k h∈intrinsic h := div_mem (P_mem h) (intrinsic_jets h 0).1
  obtain ⟨s,one,_,small⟩ := pole_inverse d.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
  have a := co.specialize (m.a:ℂ)
  have l := co.specialize (m.lam:ℂ)
  have A := rx.sub ((num O 2).mul d.shear)
  have B := ((((num O 2).mul d.shear).mul a).mul ((l.mul sk).sub ((num O 2).mul rt))).sub
    ((((num O 4).mul rx).mul (a.pow 2)).mul (sk.pow 3))
  simp only [Nat.cast_ofNat,zero_pow (by decide : 3≠0),mul_zero,sub_zero] at A B
  obtain ⟨p,rp,eq⟩ := linear d rx mp (dP1 h) A B (noRatio d.nw q)
  refine ⟨p,rp,?_⟩
  linear_combination eq

theorem unscaled (d : Time0u.Base h O co w) (rx : Reduces O (X h) x)
    (mt : torque h∈O) (q : x=w ∨ 2*x=w) :
    ∃ p v, Reduces O (P h) p ∧ Reduces O (torque h) v ∧
    (x-w)*p+putConstant co (m.a:ℂ)*w*(putConstant co (m.lam:ℂ)-2*v)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨s,one,_,small⟩ := pole_inverse d.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
  have rt := Reduces.self (⟨_,mt⟩:O)
  have a := co.specialize (m.a:ℂ)
  have l := co.specialize (m.lam:ℂ)
  have A := ((num O 2).mul rx).sub ((num O 2).mul d.shear)
  have B := ((((num O 2).mul d.shear).mul a).mul (l.sub ((num O 2).mul rt))).sub
    ((((num O 4).mul rx).mul (a.pow 2)).mul (sk.pow 2))
  simp only [Nat.cast_ofNat,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at A B
  obtain ⟨p,rp,eq⟩ := linear d rx (P_mem h) (dP h) A B (noDouble d.nw q)
  refine ⟨p,_,rp,rt,?_⟩
  apply mul_left_cancel₀ (show (2:ResidueField O)≠0 by norm_num)
  linear_combination eq

theorem regular_iff (d : Time0u.Base h O co w) (rx : Reduces O (X h) x)
    (rt : Reduces O (torque h/k h) t) (q : x=w ∨ 2*x=w ∨ 16*x=7*w ∨ 3*x=2*w)
    (mt : t=0 → torque h∈O ∧ (x=w ∨ 2*x=w)) :
    P h∈O ↔ t=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  constructor
  · intro ip
    obtain ⟨p,rp,eq⟩ := scaled d rx rt q
    obtain ⟨s,one,_,small⟩ := pole_inverse d.out
    have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
    have v := smulW1f sk ip
    rw [mul_comm,←div_eq_mul_inv] at v
    rw [rp.unique v,mul_zero] at eq
    have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    exact (mul_eq_zero.mp eq.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (show (4:ResidueField O)≠0 by norm_num) na) d.nw)
  · intro et
    obtain ⟨p,v,rp,_⟩ := unscaled d rx (mt et).1 (mt et).2
    exact as_member rp

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
