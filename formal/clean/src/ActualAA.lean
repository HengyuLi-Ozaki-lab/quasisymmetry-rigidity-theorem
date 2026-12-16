import BoxAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



theorem jets (nt : torque h≠0) {v z : K} (ev : v*z=1)
    (l : δ z/z ∈ ringA h) (n : ℕ) : v*δ^[n] z ∈ ringA h := by
  induction n with
  | zero =>
    change v*z∈ _
    rw [ev]; exact one_mem _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have a := add_mem (stable nt _ ih) (mul_mem l ih)
    convert a using 1
    rw [show v=z⁻¹ from eq_inv_of_mul_eq_one_left ev,
      Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      div_eq_mul_inv]
    ring

theorem actual (r : Remaining) (nt : torque h≠0) {s t : K} (sm : s^2∈ringA h) (tm : t∈ringA h)
    (sk : s*t*k h=1) (tz : s^2*t*torque h=1) :
    Frame (ringA h) s t (symbolW0q h r) := by
  have co := memC h
  have mw := lo h _ (memW h)
  have ia : (realInclusion m.a)⁻¹ ∈ ringA h := by simpa only [map_inv₀] using co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨co,sm,tm,?_,mul_ne_zero (left_ne_zero_of_mul (sk.symm ▸ one_ne_zero : s*t*k h ≠ 0)) (basis_ne h r),?_⟩
  · change (s*t*(k h*realInclusion m.a))⁻¹∈ringA h
    rw [←mul_assoc,sk,one_mul]
    exact ia
  have kg (n : ℕ) : s^1*t^1*δ^[n] (k h)∈ringA h := by
    rw [pow_one,pow_one]
    exact jets nt sk (memX h) n
  have jg (n : ℕ) : s^0*t^0*δ^[n] (j h)∈ringA h := by
    rw [shear] at mw
    have j0 := (ringA h).mul_mem ia mw
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (_*j h) ∈ ringA h at j0
    rw [inv_mul_cancel_left₀ na] at j0
    rw [pow_zero,pow_zero,one_mul,one_mul]
    induction n with
    | zero => exact j0
    | succ n ih => rw [Function.iterate_succ_apply'];exact stable nt _ ih
  have wg : s^0*t^0*W h∈ringA h := by rw [pow_zero,pow_zero,one_mul,one_mul]; exact lo h _ (memW h)
  have re (x : ℝ) : s^0*t^0*realInclusion x∈ringA h := by
    rw [pow_zero,pow_zero,one_mul,one_mul]; exact co (x:ℂ)
  have xg (n : ℕ) : s^0*t^0*δ^[n] (X h)∈ringA h := by
    rw [pow_zero,pow_zero,one_mul,one_mul];exact Built.x _
  have tg (n : ℕ) : s^2*t^1*δ^[n] (torque h)∈ringA h := by
    rw [pow_one]; exact jets nt tz (memY h) n
  intro i hi
  interval_cases i
  · exact kg 0
  · exact jg 0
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
  · exact kg 1
  · exact kg 2
  · exact kg 3
  · exact kg 4
  · exact kg 5
  · exact kg 6
  · exact jg 1
  · exact jg 2
  · exact jg 3
  · exact jg 4
  · exact jg 5
  · exact jg 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kg 7
  · exact jg 7
  · exact re (r.f₄ 0)
  · exact re (r.f₄ 1)
  · exact re (r.f₄ 2)
  · exact re (r.f₄ 3)
  · exact re (r.f₄ 4)
  · exact wg
  · exact xg 0
  · exact xg 1
  · exact xg 2
  · exact xg 3
  · exact xg 4
  · exact xg 5
  · exact xg 6
  · exact xg 7
  · exact xg 8
  · exact xg 9
  · exact tg 0
  · exact tg 1
  · exact tg 2
  · exact tg 3
  · exact tg 4
  · exact tg 5
  · exact tg 6
  · exact tg 7
  · exact tg 8
  · exact tg 9




end LiftAA
end QSR.Integration.Ord.AxisField.Lower
