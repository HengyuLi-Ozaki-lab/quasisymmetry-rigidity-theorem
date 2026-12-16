import LargeGe
import WholeGe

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

variable {r : Remaining}
noncomputable def headRate (a w t : ℂ) := -2*a*t/w
noncomputable def shearChange (h : Ready u m) (w : ℂ) : K := k h*(W h-c w)
noncomputable def remShear (h : Ready u m) (w : ℂ) : K :=
    c ((m.a:ℂ)*m.lam)-(shearChange h w)^2-c ((m.a:ℂ)^2)*(k h)⁻¹^2

theorem Center.readRem (s : Center h r O w t) :
    Reduces O (remShear h w)
      (putConstant s.co ((m.a:ℂ)*m.lam-(headRate m.a w t)^2)) := by
  have v := (s.co.specialize ((m.a:ℂ)^2)).mul (s.eta.pow 2)
  rw [zero_pow (by decide : 2≠0),mul_zero] at v
  unfold remShear
  rw [map_sub,map_pow]
  have y := ((s.co.specialize ((m.a:ℂ)*m.lam)).sub (s.shear.pow 2)).sub v
  rw [sub_zero] at y
  exact y

theorem Center.shifted (s : Center h r O w t) :
    δ (shearChange h w-c (headRate m.a w t)) =
      -c w*(shearChange h w-c (headRate m.a w t))+
      (X h-c w)*shearChange h w-c (2*(m.a:ℂ))*(torque h/k h-c t)+
      (k h)⁻¹*remShear h w := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr s.nw
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,s.sq,map_mul,map_neg,neg_mul]
  have dw : δ (W h) = c m.a*c m.lam/k h^2-(c m.a)^2/k h^4-
      2*(c m.a*torque h/k h^2)+c w^2-W h^2 := by
    rw [id]
    change δ (W h) = realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2)+ -q68 h-W h^2
    have law : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    linear_combination law
  have f (a : ℂ) : δ (c a)=0 := Derivation.map_algebraMap δ a
  unfold remShear shearChange headRate
  rw [map_sub,f,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,f,sub_zero,dw]
  simp only [c,map_div₀,map_mul,map_neg,map_ofNat,map_pow,X] at nw ⊢
  field_simp
  ring

theorem short_ratio {z u : K} (n : ¬short h O z) (s : short h O u) :
    Reduces O (u/z) 0 := by
  by_cases v : u=0
  · rw [v,zero_div];exact Reduces.zero O
  apply (small_iff (div_ne_zero v (dominant h O n).1)).mpr
  rw [inv_div]
  exact fun j=>n (short_of_ratio v s j)

theorem Center.readChange (s : Center h r O w t)
    (sm : short h O (X h-c w) ∧ short h O (torque h/k h-c t)) :
    short h O (shearChange h w-c (headRate m.a w t)) := by
  let z := shearChange h w-c (headRate m.a w t)
  have mz : z ∈ intrinsic h := by
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact sub_mem (mul_mem (intrinsic_jets h 0).1
      (sub_mem (l (first_coords h).2.1) ((intrinsic h).algebraMap_mem _))) ((intrinsic h).algebraMap_mem _)
  have sz : Reduces O z 0 := by
    have e := s.shear.sub (s.co.specialize (-2*(m.a:ℂ)*t/w))
    rw [sub_self] at e
    exact e
  by_contra n
  have nc : ¬short h O z := n
  have nz := (dominant h O nc).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have se := short_of_big h O s.eta (z:=(k h)⁻¹) (by rw [mul_inv_cancel₀ nk];exact O.one_mem)
  have a := smulW1f (short_ratio nc sm.1) (as_member s.shear)
  have b := smulW1f (short_ratio nc sm.2) (s.co (2*(m.a:ℂ)))
  have d := smulW1f (short_ratio nc se) (as_member s.readRem)
  have v : Reduces O (δ z/z) (putConstant s.co (-w)) := by
    have e := ((((s.co.specialize w).neg.add a).sub b).add d)
    rw [add_zero,sub_zero,add_zero,←map_neg] at e
    have eq : δ z= -c w*z+(X h-c w)*shearChange h w-
        c (2*(m.a:ℂ))*(torque h/k h-c t)+(k h)⁻¹*remShear h w := s.shifted
    rw [eq]
    convert e using 1
    unfold shearChange c
    field_simp
    ring
    rw [map_neg]
  obtain ⟨q,_,lt,g⟩ := s.tangent.slope mz sz nc
  have h := (putConstant s.co).injective (v.unique g)
  have r : (1:ℂ)=(q:ℂ) := by
    apply mul_right_cancel₀ s.nw
    linear_combination -h
  have p : (1:ℚ)=q := by exact_mod_cast r
  linarith

end QSR.Integration.Ord.AxisField.Lower.FastGe
