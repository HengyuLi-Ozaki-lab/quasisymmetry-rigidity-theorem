import CenterGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

structure Tangent (h : Ready u m) (O : ValuationSubring K) (w x t : ℂ) : Prop where
  co : ConstantsIn O
  base : Time0u.Base h O co (putConstant co w)
  rx : Reduces O (X h) (putConstant co x)
  rt : Reduces O (torque h/k h) (putConstant co t)
  nx : putConstant co x ≠ 0
  shear : k h*(W h-c w) ∈ O

theorem Center.tangent {r : Remaining} (s : Center h r O w t) : Tangent h O w w t :=
  ⟨s.co,s.st.base,s.st.rx,s.st.rt,s.st.base.nw,as_member s.shear⟩

abbrev short (h : Ready u m) (O : ValuationSubring K) (z : K) :=
   Reduces O (k h*z^2) 0

theorem dominant {z : K} (h : Ready u m) (O : ValuationSubring K)
    (n : ¬ short h O z) : z≠0 ∧ (k h*z^2)⁻¹∈O := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : z≠0 := by
    rintro rfl
    apply n
    unfold short
    rw [zero_pow (by decide : 2≠0),mul_zero]
    exact Reduces.zero O
  exact ⟨nz,by simpa only [small_iff (mul_ne_zero nk (pow_ne_zero _ nz)),not_not] using
    (show ¬ Reduces O (k h*z^2) 0 from n)⟩

theorem slopeId {z k : K} (nk : k≠0) (nz : z≠0) :
    δ (k*z^2)⁻¹/(k*z^2)⁻¹= -(δ k/k)-2*(δ z/z) := by
  rw [Derivation.leibniz_inv,Derivation.leibniz,Derivation.leibniz_pow]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem Tangent.slope (g : Tangent h O w x t) {z : K} (mz : z∈intrinsic h)
    (sz : Reduces O z 0) (n : ¬short h O z) :
    ∃ q : ℚ, 0<q ∧ 2*q≤1 ∧
      Reduces O (δ z/z) (putConstant g.co (-(q:ℂ)*x)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨nz,iv⟩ := dominant h O n
  have mz' : (k h*z^2)⁻¹∈intrinsic h := inv_mem (mul_mem (intrinsic_jets h 0).1 (pow_mem mz 2))
  have nz' := inv_ne_zero (mul_ne_zero nk (pow_ne_zero 2 nz))
  have rz := g.base.tng.2.2.1 _ mz
  rw [one_mul] at rz
  have v := Reduces.self (⟨_,rz⟩:O)
  obtain ⟨q,p,eq⟩ := g.base.strict mz nz sz v g.rx
  rw [eq] at v
  have d : Reduces O (δ (k h*z^2)⁻¹/(k h*z^2)⁻¹)
      ((2*(q:ResidueField O)-1)*putConstant g.co x) := by
    rw [slopeId nk nz]
    convert g.rx.neg.sub ((num O 2).mul v) using 1
    ring
  refine ⟨q,p,?_,by rw [map_mul,map_neg,map_ratCast];exact v⟩
  by_cases e : Reduces O (k h*z^2)⁻¹ 0
  · obtain ⟨s,ps,l⟩ := g.base.strict mz' nz' e d g.rx
    have z := mul_right_cancel₀ g.nx l
    have y : 2*q-1= -s := by exact_mod_cast z
    linarith
  · have c : ((k h*z^2)⁻¹)⁻¹∈O := by simpa only [small_iff nz',not_not] using e
    have y := smulW1f (g.base.still _ mz' iv) c
    rw [div_eq_mul_inv] at d
    have j := (mul_eq_zero.mp (d.unique y)).resolve_right g.nx
    have p : 2*q-1=0 := by exact_mod_cast j
    linarith

end QSR.Integration.Ord.AxisField.Lower.FastGe
