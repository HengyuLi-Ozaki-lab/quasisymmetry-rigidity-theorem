import EntryAS
import GradedAT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

theorem exprMember {v : ℕ → K} (j : ∀ x, v x ∈ O) (z : FourthAT.Expr) :
    z.eval v ∈ O := by
  induction z with
  | atom i => exact j i
  | lit n => exact natCast_mem O.toSubring n
  | add _ _ a b => exact O.toSubring.add_mem a b
  | mul _ _ a b => exact O.toSubring.mul_mem a b
  | neg _ a => exact O.toSubring.neg_mem a
  | pow _ n a => exact O.pow_mem a n

theorem scaledMember (co : ConstantsIn O) (a : Physical h s O r σ) (i : ℕ) :
    FourthAT.scaling (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion (r.n₂)) i∈O := by
  have j := a.old.side.mem
  by_cases iq : 25 ≤ i
  · rw [FourthAT.scaling_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i iq]
    exact O.zero_mem
  have l : i ≤ 24 := by omega
  interval_cases i
  · exact j 2
  · exact j 3
  · exact j 4
  · exact j 1
  · exact j 14
  · exact j 5
  · exact j 6
  · exact j 7
  · exact j 8
  · exact member131 j x0AG
  · exact member131 j x1AG
  · exact member131 j x2AG
  · exact member131 j x3AG
  · exact member131 j v0AG
  · exact member131 j v1AG
  · exact member131 j v2AG
  · exact member131 j v3AG
  · exact co (r.m₂ 0:ℂ)
  · exact co (r.m₂ 1:ℂ)
  · exact co (r.m₂ 2:ℂ)
  · exact co (r.f₃ 0:ℂ)
  · exact co (r.f₃ 1:ℂ)
  · exact co (r.f₃ 2:ℂ)
  · exact co (r.f₃ 3:ℂ)
  · exact co (r.n₂:ℂ)

theorem back4 {T x z : K} (n : η ≠ 0)
    (d : Tiny134 O (η^4) (T*x+η^4*z)) (k : z∈O) (u : T⁻¹∈O) (l : T≠0) :
    x/η^4∈O := by
  have m := as_member d
  rw [add_div,mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at m
  have b := O.toSubring.mul_mem u (O.toSubring.sub_mem m k)
  rwa [add_sub_cancel_right,←mul_div_assoc,inv_mul_cancel_left₀ l] at b

end QSR.Integration.Ord.AxisField.Lower.OriginAS
