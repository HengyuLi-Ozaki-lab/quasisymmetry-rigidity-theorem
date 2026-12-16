import Closed0w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x : ResidueField O}


variable {co : ConstantsIn O} {t : ResidueField O}

theorem stationaryFourth (r : Remaining) (rows : FieldRows h r)
    (u : Time0u.Base h O co w) (rx : Reduces O (X h) x) (rt : Reduces O (torque h/k h) t) :
    allShape (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
      (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ))
      w x 0 0 t (t*x) (t*x^2) (t*x^3) = 0 := by
  obtain ⟨η,eq,_,small⟩ := pole_inverse u.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨η,eq_inv_of_mul_eq_one_left eq,small⟩
  obtain ⟨_,_,_,_,rd,_⟩ := u.values
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have re := u.still _ (intrinsic_stable h _ (l (first_coords h).2.2.2)) (as_member rd)
  have rf := Equal0v.derivative u rx (torsion_mem h) rt
  have rj := Equal0v.derivative u rx (intrinsic_stable h _ (torsion_mem h)) rf
  rw [mul_assoc,←pow_two] at rj
  have ro := Equal0v.derivative u rx
    (intrinsic_stable h _ (intrinsic_stable h _ (torsion_mem h))) rj
  rw [mul_assoc,←pow_succ] at ro
  exact fullRed r rows u.tng co sk u.shear rx rd re rt rf rj ro

theorem fullRatio (r : Remaining) (rows : FieldRows h r)
    (u : Time0u.Base h O co w) (rx : Reduces O (X h) x)
    (rt : Reduces O (torque h/k h) t) (nt : t≠0) :
    x=w ∨ (2*t^2*w+9*x-4*w=0 ∧ (16*x=7*w ∨ 3*x=2*w)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_cases eq : x=w
  · exact Or.inl eq
  have a : putConstant co (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sq := u.sq
  rw [FaceZ.constant,map_mul] at sq
  have v := Equal0v.stationary r rows u rx rt
  have hs := (mul_eq_zero.mp v.odd).resolve_left (mul_ne_zero nt (sub_ne_zero.mpr eq))
  refine Or.inr ⟨hs,?_⟩
  have hl := stationaryMode _ _ _ _ _ _ _ _ _ sq v.even hs (stationaryFourth r rows u rx rt)
  have k₁ := (mul_eq_zero.mp hl).resolve_left (pow_ne_zero _ u.nw)
  have k₂ := (mul_eq_zero.mp k₁).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr eq))
  rcases mul_eq_zero.mp k₂ with k₃|k₃
  · have k₄ := (mul_eq_zero.mp k₃).resolve_left
      (mul_ne_zero (show (144:ResidueField O)≠0 by norm_num) (pow_ne_zero _ a))
    exact Or.inl (sub_eq_zero.mp k₄)
  · exact Or.inr (sub_eq_zero.mp k₃)

def Modes (h : Ready u m) (r : Remaining) : Prop :=
  ∀ (O : ValuationSubring K) (co : ConstantsIn O), k h∉O → X h∈O →
    ∃ w x t, Equal0v.Stationary h r O co w x t ∧ x≠0 ∧
      ((t=0 ∧ torque h∈O ∧ (x=w ∨ 2*x=w)) ∨
        (t≠0 ∧ (x=w ∨ (2*t^2*w+9*x-4*w=0 ∧ (16*x=7*w ∨ 3*x=2*w)))))

theorem modes (r : Remaining) (rows : FieldRows h r) (l : Time0u.Limits h r) :
    Modes h r := by
  intro O co out mx
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,x,t,v⟩ := Equal0v.byLimits r rows l co out mx
  have nw := v.base.nw
  by_cases nt : t=0
  · subst t
    have small := smallRatio r rows v.base v.rx v.rt
    refine ⟨w,x,0,v,?_,Or.inl ⟨rfl,bounded r rows v.base v.rt,small⟩⟩
    intro z
    rcases small with h|h
    · exact nw (h.symm.trans z)
    · rw [z,mul_zero] at h;exact nw h.symm
  have full := fullRatio r rows v.base v.rx v.rt nt
  refine ⟨w,x,t,v,?_,Or.inr ⟨nt,full⟩⟩
  intro z
  rcases full with h|⟨_,h|h⟩
  · exact nw (h.symm.trans z)
  · rw [z,mul_zero] at h
    exact mul_ne_zero (by norm_num) nw h.symm
  · rw [z,mul_zero] at h
    exact mul_ne_zero (by norm_num) nw h.symm

end QSR.Integration.Ord.AxisField.Lower.Fast0w
