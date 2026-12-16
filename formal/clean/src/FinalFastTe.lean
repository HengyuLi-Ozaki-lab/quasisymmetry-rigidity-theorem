import BranchTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
open FastGe

theorem constantTe {N α β η : ℝ}
    (fin : ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → P h∈O ∧ δ (mass h)∈O)
    (pol : ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → PairTe h O N α β η) :
    ∃ γ θ : ℝ, P h ^2-realInclusion α*U₀ h-realInclusion β*P h=realInclusion γ ∧
      δ (mass h)= -2*realInclusion N*q68 h*U₀ h+realInclusion η*P h+realInclusion θ := by
  have all (O : ValuationSubring K) (co : ConstantsIn O) : PairTe h O N α β η := by
    by_cases ik : k h∈O
    · obtain ⟨ip,id⟩ := fin O co ik
      have iu : U₀ h∈O := O.toSubring.pow_mem ik 2
      have iq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
      have ci (z : ℝ) : realInclusion z∈O := co _
      have cm (z : ℝ) : realInclusion z*P h∈O := O.toSubring.mul_mem (ci z) ip
      have ct : (2:K)∈O := by rw [←one_add_one_eq_two]; exact O.toSubring.add_mem O.toSubring.one_mem O.toSubring.one_mem
      refine ⟨O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.pow_mem ip 2)
        (O.toSubring.mul_mem (ci α) iu)) (cm β),O.toSubring.sub_mem (O.toSubring.add_mem id ?_) (cm η)⟩
      exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem ct (ci N)) iq) iu
    exact pol O co ik
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rc : conjugateK (q68 h) = q68 h := by
    unfold q68
    rw [map_mul,conjugateK_constant,conjugateK_constant,Complex.conj_ofReal,Complex.conj_ofReal]
  obtain ⟨γ,g⟩ := real_of_regular (reg:=fun O co => (all O co).1)
    (by simp only [map_sub,map_pow,map_mul,U₀,rk,conjR0h,realP])
  obtain ⟨θ,e⟩ := real_of_regular (reg:=fun O co => (all O co).2)
    (by simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,U₀,rk,conjR0h,realP,
      conjugateK_delta,mass,(realCoords0h h).2,rc])
  exact ⟨γ,θ,g,by rw [←e];ring⟩

end QSR.Integration.Ord.AxisField.Lower.FastTc
