import BranchesW1i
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

variable {R : ResidueField O}

def TorqueW1i (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let τ := inc (torsion h)
  (X h/k h∈O → ∃ d t, Reduces O (X h/k h) d ∧ Reduces O (τ/k h) t ∧
    1+4*t^2+4*d^2=0 ∧ (t=0 ↔ d^2 = -(1/4))) ∧
  (X h/k h∉O → ∃ t, Reduces O (τ/X h) t ∧ t≠0 ∧ 1+t^2=0)

theorem torqueW1i (g : MovingW1i h O η R) (co : ConstantsIn O)
    (rat : RatiosW1i h O co) : TorqueW1i h O := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nA : A ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ma : A∈FW1g h := (FW1g h).algebraMap_mem _
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*((k h)⁻¹)^2 := by
    dsimp [V76,S74,q68,A,τ]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have ms : V76 h+2*A*τ∈O := by
    rw [s]
    exact O.toSubring.sub_mem (O.toSubring.mul_mem (co _) (co _))
      (O.toSubring.mul_mem (O.pow_mem (co _) 2) (O.pow_mem (as_member g.st) 2))
  have swap (b : K) (small : Reduces O b⁻¹ 0) (z : ResidueField O)
      (zv : Reduces O (V76 h/b) z) : ∃ t, Reduces O (τ/b) t ∧ 2*a*t = -z := by
    have e := (smulW1f small ms).sub zv
    rw [show b⁻¹*(V76 h+2*A*τ)-V76 h/b=2*A*(τ/b) by simp only [div_eq_mul_inv];ring,zero_sub] at e
    have it := divideW1f g.base (mul_mem (show (2:K)∈FW1g h from natCast_mem _ 2) ma)
      (mul_ne_zero two_ne_zero nA) (as_member e)
    have r := Reduces.self (⟨_,it⟩:O)
    have tw : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    exact ⟨_,r,((tw.mul (co.specialize (m.a:ℂ))).mul r).unique e⟩
  constructor
  · intro ok
    obtain ⟨d,z,md,hz,f,iffz⟩ := rat.1 ok
    obtain ⟨t,mt,e⟩ := swap _ g.st _ hz
    refine ⟨d,t,md,mt,?_,?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 na)
      rw [mul_zero]
      linear_combination f + (2*a*t-z)*e
    · rw [←iffz,←neg_eq_zero (a:=z),←e,mul_eq_zero,or_iff_right (mul_ne_zero two_ne_zero na)]
  · intro bad
    obtain ⟨z,hz,nz,f⟩ := rat.2 bad
    obtain ⟨t,mt,e⟩ := swap _ (show Reduces O (X h)⁻¹ 0 by
      rw [← eq_inv_of_mul_eq_one_left g.one];exact g.te) _ hz
    refine ⟨t,mt,?_,?_⟩
    · intro h0
      rw [h0,mul_zero] at e
      exact nz (neg_eq_zero.mp e.symm)
    · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ResidueField O)≠0) (pow_ne_zero 2 na))
      rw [mul_zero]
      linear_combination f + (2*a*t-z)*e

end QSR.Integration.Ord.AxisField.Lower
