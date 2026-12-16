import BodyArcAlgebra

/-! The actual rates in normalized arclength, and the conversion back to
the derivative on the marked open interval. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (pin : Pivot.PinneyCase m)

theorem x_rate (s : ℝ) :
    HasDerivAt (fun t => (atTime h pin t).x)
      ((atTime h pin s).y/(atTime h pin s).x) s := by
  have hf := (Pivot.scale_pos m).ne'
  have hk := (Pivot.positive h (s/Pivot.f m)).ne'
  have d : DifferentiableAt ℝ (Pivot.k m) (s/Pivot.f m) :=
    (h.analytic _).2.1.differentiableAt
  have sh := (hasDerivAt_id' s).div_const (Pivot.f m)
  have v := (d.hasDerivAt.comp s sh).div_const (Pivot.f m)
  apply v.congr_deriv
  simp only [atTime,Pivot.Y,Pivot.V₁]
  field_simp
  ring

theorem y_rate (s : ℝ) :
    HasDerivAt (fun t => (atTime h pin t).y)
      ((atTime h pin s).M - 2*(atTime h pin s).x^2) s := by
  simp only [atTime,div_pow]
  exact (pin.laws s).2.2.1

theorem arc_frame (r : Remaining) (s : ℝ) :
    (m.params r).k (idx h s) = Pivot.f m * (atTime h pin s).x ∧
    (m.params r).τ (idx h s) = Pivot.f m * (atTime h pin s).turnRate := by
  let p := atTime h pin s
  have hf := (Pivot.scale_pos m).ne'
  constructor
  · change Pivot.k m (s/Pivot.f m) = Pivot.f m * (Pivot.k m (s/Pivot.f m)/Pivot.f m)
    field_simp
  · have a : p.σ * (m.params r).τ (idx h s) / Pivot.f m = p.t + p.c/p.x^2 := by
      simp only [p,atTime,div_pow]
      exact (pin.laws s).2.2.2.2
    change _ = Pivot.f m * (p.σ * (p.t + p.c/p.x^2))
    rw [← a]
    field_simp
    linear_combination -((m.params r).τ (idx h s)) * p.hs

theorem triple_rates {P : ℝ → Triple} {s : ℝ} {dw : Triple} (hp : HasDerivAt P dw s) :
    HasDerivAt (fun t => (P t).1) dw.1 s ∧
    HasDerivAt (fun t => (P t).2.1) dw.2.1 s ∧
    HasDerivAt (fun t => (P t).2.2) dw.2.2 s := by
  have b := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hp
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hp,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s b,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s b⟩

theorem dL_rate {P : ℝ → Triple} {s : ℝ} {dw : Triple} (hp : HasDerivAt P dw s) :
    HasDerivAt (fun t => (atTime h pin t).L (P t)) ((atTime h pin s).dL (P s) dw) s := by
  let p := atTime h pin s
  have dx := x_rate h pin s
  have dy := y_rate h pin s
  obtain ⟨v,w,z⟩ := triple_rates hp
  have hy := (dy.mul w).div (dx.const_mul p.c) (mul_ne_zero p.hc.ne' p.hx.ne')
  exact v.prodMk ((w.div dx p.hx.ne').prodMk
    (((dx.mul z).sub hy).const_mul p.σ))

theorem scalar_time {G : m.interval → ℝ} {H : ℝ → ℝ} {v s : ℝ}
    (eq : ∀ t : ℝ, G (idx h t) = H t) (d : HasDerivAt H v s) :
    m.D G (idx h s) = Pivot.f m * v := by
  let f := Pivot.f m
  let U := fun t => t*f
  have hf : f ≠ 0 := (Pivot.scale_pos m).ne'
  have us : U (s/f) = s := div_mul_cancel₀ _ hf
  have du : HasDerivAt U f (s/f) := by
    simpa only [one_mul] using (hasDerivAt_id' (s/f)).mul_const f
  have e : ∀ t : m.interval, G t = (H ∘ U) t.val := by
    intro t
    rw [Function.comp_apply,← eq]
    have k : idx h (U t.val) = t := Subtype.ext (mul_div_cancel_right₀ t.val hf)
    rw [k]
  rw [← us] at d
  exact arcD e (idx h s) ((d.comp (s/f) du).congr_deriv (mul_comm _ _))

end QSR.Integration.Ord.Lead.Perm.Body
