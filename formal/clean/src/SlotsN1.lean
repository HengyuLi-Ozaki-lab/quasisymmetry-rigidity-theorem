import FlowN1
import LiftN1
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
variable {d : ℕ}

theorem tdotN1 (h : Ready u m) : timeW1m (U h)⁻¹ (k h)⁻¹= -xkW1m h*(k h)⁻¹ := by
  unfold timeW1m xkW1m X
  rw [Derivation.leibniz_inv,smul_eq_mul,div_eq_mul_inv]
  ring

theorem slotsN1 (h : Ready u m) (r : Remaining) (co : ConstantsIn O)
    (gx : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (xkW1m h)) (ge : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 1 1 0 (δ ((U h)⁻¹)))
    (gw : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 1 (W h)) (dg : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 2 4 2 (timeW1m (U h)⁻¹ (W h)+2)) :
    SlotsN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d (k h)⁻¹ (symbol55 h r) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have kjet (n : ℕ) : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d (if n=0 then 0 else 1) n 0
      ((k h)⁻¹ ^ 1 * (U h)⁻¹^n * δ^[n] (k h)) := by
    rw [pow_one]
    cases n with
    | zero =>
      rw [pow_zero,mul_one,Function.iterate_zero_apply,inv_mul_cancel₀ nk]
      exact constN1 _ _ _ _ _ O.one_mem (by simp)
    | succ n =>
      apply kjetN1 ge gx.neg (tdotN1 h)
      convert gx using 1
      simp only [Function.iterate_one,pow_one,xkW1m,X,div_eq_mul_inv];ring
  have ne := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ok (n i : ℕ) (a : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d i n 1 ((U h)⁻¹^n * δ^[n] (W h))) :
      GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d i n 1 ((k h)⁻¹ ^ 0 * (U h)⁻¹^n * δ^[n] (j h)) := by
    have b := a.scale (co ((m.a:ℂ)⁻¹)) (Derivation.map_algebraMap δ _)
    rw [map_inv₀,← scaled_rates68 h n,mul_assoc,mul_comm (algebraMap ℂ K _) (δ^[n] (j h)),
      mul_assoc,mul_inv_cancel₀ ne,mul_one] at b
    rwa [pow_zero,one_mul]
  have j0 : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 1 ((k h)⁻¹ ^ 0 * (U h)⁻¹^0 * j h) := by
    apply ok 0; rwa [pow_zero,one_mul,Function.iterate_zero_apply]
  have jjet (n : ℕ) : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d (if n=0 then 0 else 1) (n+1) 1
      ((k h)⁻¹ ^ 0 * (U h)⁻¹^(n+1) * δ^[n+1] (j h)) := by
    apply ok
    cases n with
    | zero => rw [pow_one,Function.iterate_one];exact gw.rate
    | succ n => exact wjetN1 ge gw dg n
  have re (z : ℝ) : GradeN1 O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ d 0 0 0 ((k h)⁻¹ ^ 0 * (U h)⁻¹^0 * realInclusion z) := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact constN1 _ _ _ _ _ (co _) (Derivation.map_algebraMap δ _)
  intro i hi
  interval_cases i
  · exact kjet 0
  · exact j0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kjet 1
  · exact kjet 2
  · exact kjet 3
  · exact kjet 4
  · exact kjet 5
  · exact kjet 6
  · exact jjet 0
  · exact jjet 1
  · exact jjet 2
  · exact jjet 3
  · exact jjet 4
  · exact jjet 5
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kjet 7
  · exact jjet 6





end QSR.Integration.Ord.AxisField.Lower
