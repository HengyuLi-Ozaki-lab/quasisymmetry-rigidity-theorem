import PhysicsAF
import SourceAF
import VarsAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





variable {τ κ ρ T x' y' z' i' : K}
  {a' b' c' t' ℓ' n' : ResidueField O}

theorem consume (nt : τ ≠ 0) (rel : T*κ=τ) (rt : Reduces O T t') (rl : Reduces O (τ⁻¹/ρ) ℓ')
    (nz : Reduces O (κ*(x'*y')+z') 0)
    (rn : Reduces O i' n') (rx : Reduces O x' a') (ry : Reduces O (i'*y'/ρ) b')
    (rz : Reduces O (T*z') c') : a'*b'+n'*c'*ℓ'=0 := by
  have u := ((nz.mul rt).mul rl).mul rn
  have v := (rx.mul ry).add ((rn.mul rz).mul rl)
  rw [zero_mul,zero_mul,zero_mul] at u
  apply v.unique
  convert u using 1
  have r : T*κ*τ⁻¹ = 1 := by rw [rel,mul_inv_cancel₀ nt]
  simp only [div_eq_mul_inv]
  linear_combination -(i'*x'*y'*ρ⁻¹)*r

def Necessary {F : Type} [Field F]
    (c w a b i l d e r0 r1 r2 u0 u1 u2 v0 v1 v2 : F) : Prop :=
  linR c w a b i d e + 3*(r0+r1*w+r2*w^2)*l = 0 ∧
  linH c w a b i d e + 3*(u0+u1*w+u2*w^2)*l = 0 ∧
  linJ c w a b i d e + (v0+v1*w+v2*w^2)*l = 0

open EqualAD ConstAE SmallAB
variable {co : ConstantsIn O} {r : Remaining} {w x d t : ResidueField O}
    {A B' C L ν D E : ResidueField O}

theorem necessary (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (sk : Reduces O (k h)⁻¹ 0)
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3))
    (y : Frame h O ρ w A B' C L ν D E) :
    ∃ h0 h1 h2 j0 j1 j2 : ℂ,
      Necessary (putConstant co (cst m)) w A B' C L D E
        (putConstant co (6*(m.a:ℂ)-cst m*m.lam/3)) (putConstant co 0)
        (putConstant co (4*(m.lam:ℂ)/9))
        (putConstant co h0) (putConstant co h1) (putConstant co h2)
        (putConstant co j0) (putConstant co j1) (putConstant co j2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨rR,rH,rJ⟩ := physics r rows g sk h0 p
  obtain ⟨sR,u0,u1,u2,v0,v1,v2,sH,sJ⟩ := source g h0 p
  have q := vars sk h0 p y
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nt := (div_ne_zero_iff.mp (h0.rt.nonzero h0.nt)).1
  have rk := div_mul_cancel₀ (torque h) nk
  have three := num O 3
  have a := co.specialize (m.a:ℂ)
  have a4 := (num O 4).mul a
  have a16 := (num O 16).mul (a.pow 2)
  simp only [Nat.cast_ofNat] at three a4 a16
  have eR := consume nt rk h0.rt y.p.dv rR three a4 (expandR q) sR
  rw [←one_mul (topH _ _ _ _ _ _ _)] at rH
  rw [←one_mul (readW0q h r tailH)] at sH
  have eH := consume nt (one_mul _) (Reduces.one O) y.p.dv rH three (Reduces.one O) (expandH q) sH
  have nJ := expandJ q
  rw [←one_mul (topJ _ _ _ _ _ _ _)] at nJ
  have eJ := consume nt rk h0.rt y.p.dv rJ (Reduces.one O) a16 nJ sJ
  refine ⟨u0+12*m.a,u1,u2,v0+12*m.a,v1,v2,?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (show (4:ResidueField O)≠0 by norm_num) na)
    simp only [show cst m=(m.a:ℂ)*(m.b:ℂ) from rfl,linR,map_zero,map_mul,map_add,map_sub,map_div₀,map_ofNat] at eR ⊢
    linear_combination eR
  · simp only [show cst m=(m.a:ℂ)*(m.b:ℂ) from rfl,linH,map_mul,map_add,map_ofNat] at eH ⊢
    linear_combination eH
  · apply mul_left_cancel₀ (mul_ne_zero (show (16:ResidueField O)≠0 by norm_num) (pow_ne_zero 2 na))
    simp only [show cst m=(m.a:ℂ)*(m.b:ℂ) from rfl,linJ,map_mul,map_add,map_ofNat] at eJ ⊢
    linear_combination eJ

end LastAF
end QSR.Integration.Ord.AxisField.Lower
