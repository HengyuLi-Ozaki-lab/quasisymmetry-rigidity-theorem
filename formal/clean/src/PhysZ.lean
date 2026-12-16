import BoxZ
import TangentT1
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
namespace FaceZ


variable {s t : K} {q : ℕ}
def torque (h : Ready u m) := inc (torsion h)

theorem growing (g : TangentT1 h O) {z v : K} (mz : z ∈ intrinsic h)
    (iz : v*z∈O) (n : ℕ) : v*δ^[n] z∈O := by
  induction n with
  | zero => exact iz
  | succ j a =>
    have mt : δ^[j] z ∈ intrinsic h := by
      clear a
      induction j with
      | zero => exact mz
      | succ j ih => rw [Function.iterate_succ_apply']; exact intrinsic_stable h _ ih
    rw [Function.iterate_succ_apply']
    by_cases z0 : δ^[j] z = 0
    · rw [z0,map_zero,mul_zero];exact O.zero_mem
    have b := g.2.2.1 _ mt
    rw [one_mul] at b
    have r := O.toSubring.mul_mem a b
    rwa [mul_assoc,mul_div_cancel₀ _ z0] at r

theorem physical (r : Remaining) (g : TangentT1 h O) (co : ConstantsIn O)
    (mw : W h ∈ O) (sm : Reduces O s 0) (tm : Reduces O t 0)
    (sk : s*t*k h=1) (tz : s^q*t*torque h=1) :
    Box O s t q (symbolW0q h r) := by
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨co,sm,tm,?_,mul_ne_zero (left_ne_zero_of_mul (sk.symm ▸ one_ne_zero : s*t*k h ≠ 0)) (basis_ne h r),?_⟩
  · change (s*t*(k h*realInclusion m.a))⁻¹∈O
    rw [←mul_assoc,sk,one_mul]
    exact ia
  have kg (n : ℕ) : s^1*t^1*δ^[n] (k h)∈O := by
    rw [pow_one,pow_one]
    exact growing (z:=k h) g (intrinsic_jets h 0).1 (by rw [sk];exact O.one_mem) n
  have jg (n : ℕ) : s^0*t^0*δ^[n] (j h)∈O := by
    rw [shear] at mw
    have j0 := O.toSubring.mul_mem ia mw
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (_*j h) ∈ O.toSubring at j0
    rw [inv_mul_cancel_left₀ na] at j0
    exact growing g (intrinsic_jets h 0).2 (by rw [pow_zero,pow_zero,one_mul,one_mul];exact j0) n
  have wg : s^0*t^0*W h∈O := by rw [pow_zero,pow_zero,one_mul,one_mul]; exact mw
  have re (x : ℝ) : s^0*t^0*realInclusion x∈O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]; exact co (x:ℂ)
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have xg (n : ℕ) : s^0*t^0*δ^[n] (X h)∈O := growing g (l (first_coords h).2.2.2)
    (by rw [pow_zero,pow_zero,one_mul,one_mul];exact g.1) n
  have tg (n : ℕ) : s^q*t^1*δ^[n] (torque h)∈O := growing (z:=torque h) g (torsion_mem h)
    (by rw [pow_one,tz]; exact O.one_mem) n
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



end FaceZ
end QSR.Integration.Ord.AxisField.Lower
