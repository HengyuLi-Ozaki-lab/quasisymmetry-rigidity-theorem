import PinField
import PinNormalization
noncomputable section

namespace QSR.PinCert

def FourScalars (c M t : ℝ) : Prop :=
  ev c M t rawA = 0 ∧ ev c M t rawB = 0 ∧ ev c M t rawC = 0 ∧ ev c M t rawE = 0

theorem normalized_system {c M t : ℝ} (hc : 0 < c) (hm : 0 < M)
    (f : FourScalars c M t) :
    Equations (1-4*c^2/M^2) (c^2/M) (t*M/c) := by
  obtain ⟨a,b,d,e⟩ := f
  unfold Equations
  rw [normalizedA c M t hc hm, normalizedB c M t hc hm,
      normalizedC c M t hc hm, normalizedE c M t hc hm, a,b,d,e]
  simp

end QSR.PinCert

namespace QSR.Integration.Pivot
open QSR.LocalJet QSR.Target Set

theorem PinneyCase.substitutions {Ω : Set V} {B : Target.Field} {Ψ : Scalar}
    {m : Mark Ω B Ψ} (pin : PinneyCase m) :
    let h := 1 - 4*(c m)^2/(M m)^2
    let x := (c m)^2/M m
    let y := t₀ m * M m / c m
    0 < h ∧ h < 1 ∧ 0 < x ∧ M m = 4*x/(1-h) ∧
      (c m)^2 = x*M m ∧ t₀ m = y*c m/M m := by
  obtain ⟨hc,hm⟩ := pin.signs
  have mp : 0 < M m := by linarith
  dsimp
  refine ⟨?_,?_,by positivity,?_,?_,?_⟩
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < M m + 2*c m by positivity)]
  · exact sub_lt_self 1 (by positivity)
  · rw [sub_sub_cancel]
    field_simp; ring
  · field_simp
  · field_simp

end QSR.Integration.Pivot
