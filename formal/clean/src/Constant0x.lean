import P0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}



theorem realP (h : Ready u m) : conjugateK (P h) = P h := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rw := (realCoords0h h).2
  have rc : conjugateK (q68 h) = q68 h := by
    unfold q68
    rw [map_mul,conjugateK_constant,conjugateK_constant,Complex.conj_ofReal,Complex.conj_ofReal]
  rw [P_expand]
  simp only [U₀,map_add,map_mul,map_pow,map_div₀,rc,rk,rw,conjR0h]

theorem real_of_regular {z : K} (real : conjugateK z=z)
    (reg : ∀ O : ValuationSubring K, ConstantsIn O → z∈O) :
    ∃ c : ℝ, z=realInclusion c := by
  have alg : IsAlgebraic ℂ z := by
    by_contra tr
    obtain ⟨v,co,out⟩ := place_over_field ℂ tr
    exact out (reg v co)
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {z})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ z
  rw [eq] at mw
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mw
  have dz : δ z=0 := by rw [←hv,Derivation.map_algebraMap]
  exact realConstantW1e dz real

theorem conicConstant (h : Ready u m)
    (reg : ∀ O : ValuationSubring K, ConstantsIn O → P h∈O) :
    ∃ c : ℝ, P h=realInclusion c ∧
      (mass h)^2=realInclusion c*U₀ h-q68 h*(U₀ h)^2-(realInclusion m.a)^2 := by
  obtain ⟨c,hc⟩ := real_of_regular (realP h) reg
  exact ⟨c,hc,by rw [←hc];exact conic h⟩

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
