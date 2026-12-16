import SlopeBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF

variable {F : Type} [_root_.Field F] [CharZero F] {X U Z A : F}

noncomputable def colB : Form65 :=
    (.mul (powHW1j (.atom 0) 2) (.add (.add
      (.mul (.mul (.lit (-2592)) (.atom 0)) (.atom 1))
      (.mul (.lit (-5184)) (.atom 2))) (.mul (.lit (10368)) (.atom 3))))

theorem jacB :
    zeroCheck (subHW1j (tangent initialB) colB).code=true := by decide +kernel

theorem isolateB (nx : X≠0)
    (h : (tangent initialB).eval (varsBB X U Z A)=0) :
    (-2592)*X*U+(-5184)*Z+(10368)*A=0 := by
  have e := exactBB jacB (varsBB X U Z A)
  rw [subHW1j_evalBB,h,zero_sub,neg_eq_zero] at e
  simp only [colB,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_neg] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 nx)

noncomputable def colC : Form65 :=
    (.mul (powHW1j (.atom 0) 4) (.add (.add
      (.mul (.mul (.lit (28368)) (.atom 0)) (.atom 1))
      (.mul (.lit (54144)) (.atom 2))) (.mul (.lit (-25344)) (.atom 3))))

theorem jacC :
    zeroCheck (subHW1j (tangent initialC) colC).code=true := by decide +kernel

theorem isolateC (nx : X≠0)
    (h : (tangent initialC).eval (varsBB X U Z A)=0) :
    (28368)*X*U+(54144)*Z+(-25344)*A=0 := by
  have e := exactBB jacC (varsBB X U Z A)
  rw [subHW1j_evalBB,h,zero_sub,neg_eq_zero] at e
  simp only [colC,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_neg] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 4 nx)

noncomputable def colF : Form65 :=
    (.mul (powHW1j (.atom 0) 5) (.add (.add
      (.mul (.mul (.lit (-364896)) (.atom 0)) (.atom 1))
      (.mul (.lit (-683136)) (.atom 2))) (.mul (.lit (303552)) (.atom 3))))

theorem jacF :
    zeroCheck (subHW1j (tangent initialF) colF).code=true := by decide +kernel

theorem isolateF (nx : X≠0)
    (h : (tangent initialF).eval (varsBB X U Z A)=0) :
    (-364896)*X*U+(-683136)*Z+(303552)*A=0 := by
  have e := exactBB jacF (varsBB X U Z A)
  rw [subHW1j_evalBB,h,zero_sub,neg_eq_zero] at e
  simp only [colF,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_neg] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 5 nx)

theorem rank (nx : X≠0)
    (b : (tangent initialB).eval (varsBB X U Z A)=0)
    (c : (tangent initialC).eval (varsBB X U Z A)=0)
    (f : (tangent initialF).eval (varsBB X U Z A)=0) :
    U=0 ∧ Z=0 ∧ A=0 := by
  have h₁ := isolateB nx b
  have h₂ := isolateC nx c
  have h₃ := isolateF nx f
  refine ⟨?_,?_,?_⟩
  · have r : (2890766942208:F)*(X*U)=0 := by
      linear_combination (-877879296)*h₁+(-5509140480)*h₂+(-429981696)*h₃
    have t := (mul_eq_zero.mp r).resolve_left (by norm_num)
    exact (mul_eq_zero.mp t).resolve_left nx
  · have r : (2890766942208:F)*(Z)=0 := by
      linear_combination (636761088)*h₁+(2996434944)*h₂+(228427776)*h₃
    have t := (mul_eq_zero.mp r).resolve_left (by norm_num)
    exact t
  · have r : (2890766942208:F)*(A)=0 := by
      linear_combination (377726976)*h₁+(120932352)*h₂+(6718464)*h₃
    have t := (mul_eq_zero.mp r).resolve_left (by norm_num)
    exact t
end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
