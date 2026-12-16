import HitFlow24

/-! A flux profile through w. Invert the flux on a straight transverse
line. Smoothness is verified at every sufficiently close line point,
not just at the base mark. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.RotationVariation QSR.TokamakMeridionalObstruction
open Set Filter
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
set_option maxHeartbeats 1300000

variable {Ω : Set V} {B : Target.Field} {p ψ : Scalar} {w v : V} {R : ℝ}

def hitLine (w v : V) (r : ℝ) := w + r • v

theorem hitLine_zero (w v : V) : hitLine w v 0 = w := by simp [hitLine]

theorem hitLine_der (w v : V) : HasDerivAt (hitLine w v) v 0 := by
  simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add w)

theorem hitLine_smooth (w v : V) : ContDiff ℝ ∞ (hitLine w v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem hit_profile (ho : Domain Ω) (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (iw : w ∈ Ω) (rw : grad ψ w ≠ 0) (pos : 0 < R) (unit : fderiv ℝ ψ w v = 1) :
    ∃ f : ℝ → ℝ, ∀ᶠ d in 𝓝 (0:ℝ), hitLine w v d ∈ band Ω ψ w R ∧
      ContDiffAt ℝ ∞ f (ψ (hitLine w v d)) ∧
      totalPressure p B (hitLine w v d) = f (ψ (hitLine w v d)) := by
  let l := hitLine w v
  let P := ψ ∘ l
  let T := totalPressure p B ∘ l
  have l0 : l 0 = w := hitLine_zero w v
  have near : ∀ᶠ d in 𝓝 (0:ℝ), l d ∈ strip Ω ψ w R := by
    have i : l 0 ∈ strip Ω ψ w R := by rw [l0]; exact strip_entire ho hf iw rw pos ⟨subset_closure iw,rfl⟩
    exact (hitLine_smooth w v).continuous.continuousAt
      ((strip_open ho hf w R).mem_nhds i)
  have sm (d : ℝ) (hi : l d ∈ Ω) : ContDiffAt ℝ ∞ P d :=
    (smoothAt_of_near hf.smoothFlux (subset_closure hi)).comp d (hitLine_smooth w v).contDiffAt
  have at0 := sm 0 (l0.symm ▸ iw)
  have one : (1:WithTop ℕ∞) ≤ ∞ := by simp
  have dl : HasDerivAt l v 0 := hitLine_der w v
  have e : HasDerivAt P 1 0 := by
    have s := (smoothAt_of_near hf.smoothFlux (subset_closure (show l 0 ∈ Ω from l0.symm ▸ iw)))
    have z := (s.differentiableAt one).hasFDerivAt.comp_hasDerivAt 0 dl
    rw [l0,unit] at z
    exact z
  have reg : fderiv ℝ P 0 ≠ 0 := by
    intro h
    have eq := congrArg (fun g : ℝ →L[ℝ] ℝ => g 1) (e.hasFDerivAt.fderiv.symm.trans h)
    simp at eq
  have de := e.hasFDerivAt_equiv one_ne_zero
  let Q := at0.localInverse de one
  let f := T ∘ Q
  have eq : T =ᶠ[𝓝 (0:ℝ)] f ∘ P := by
    have left : Q ∘ P =ᶠ[𝓝 (0:ℝ)] id := (at0.hasStrictFDerivAt' de one).eventually_left_inverse
    exact (left.fun_comp T).symm
  have regNear := (at0.fderiv_right (m:=∞) (by simp)).continuousAt.eventually_ne reg
  refine ⟨f,?_⟩
  filter_upwards [near,regNear,eq.eventuallyEq_nhds] with d i r e'
  have st : ContDiffAt ℝ ∞ T d :=
    (total_smooth he i.1).comp d (hitLine_smooth w v).contDiffAt
  exact ⟨strip_band le_rfl i,QSR.RegularProfile.contDiffAt_of_factor (ψ:=P) (x:=d) (P:=f) one st (sm d i.1) r e',
    e'.self_of_nhds⟩

end QSR.DC.Rate
