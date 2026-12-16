import ActualGh


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
theorem structure_of_seven (g : FastGf.Seven h r O w x t) (lab : Chosen m r) :
    Run h O (axisS h w t) w (profile7 m r w) (axisZ h w) (axisX h w) (axisT h w t) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns : c (t*m.a/w^2)≠0 := (map_ne_zero _).mpr (div_ne_zero
    (mul_ne_zero g.nt (Complex.ofReal_ne_zero.mpr m.a_ne)) (pow_ne_zero _ g.nw))
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have c0 (a : ℂ) : c a∈intrinsic h := (intrinsic h).algebraMap_mem _
  have ms : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr
    (by rw [inv_inv];exact g.st.base.out)
  have mi (a : K) (ma : a∈intrinsic h) (j : ℕ) : δ^[j] a∈intrinsic h := by
    induction j with
    | zero => exact ma
    | succ j b => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ b
  refine ⟨g.co,div_ne_zero ns nk,?_,div_mem (c0 _) mk,g.nw,div_mem mw (c0 _),
    fun j=>div_mem (mi _ mx j) (pow_mem (c0 _) _),
    fun j=>div_mem (mul_mem (mul_mem (show (32:K)∈intrinsic h from
      by simpa only [map_ofNat,c] using c0 32) (c0 _))
      (div_mem (mi _ (torsion_mem h) j) mk)) (pow_mem (c0 _) _),
    ?_,?_,?_,diffS h w t g.nw,diffZ g lab,fun j=>diffX h w j g.nw,fun j=>diffT h w t j g.nw⟩
  · unfold axisS
    rw [div_eq_mul_inv,mul_comm]
    exact smulW1f ms (g.co _)
  · have z := g.st.base.shear.div (g.co.specialize w) g.st.base.nw
    rw [div_self g.st.base.nw,←map_one (putConstant g.co)] at z
    exact z
  · have z := g.st.rx.div (g.co.specialize w) g.st.base.nw
    rw [←map_div₀,show x/w=7/16 by rw [g.scale,mul_div_cancel_right₀ _ g.nw]] at z
    unfold axisX
    rw [Function.iterate_zero_apply,pow_one]
    exact z
  · have z := (g.co.specialize (32*t)).mul g.st.rt
    rw [←map_mul,show (32:ℂ)*t*t=1 by rw [mul_assoc,←pow_two,g.e];norm_num] at z
    rw [map_mul,map_ofNat] at z
    unfold axisT
    rw [Function.iterate_zero_apply,pow_zero,div_one]
    exact z
end QSR.Integration.Ord.AxisField.Lower.FastGh
