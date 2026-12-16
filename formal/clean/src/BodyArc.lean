import BodyArcRate

/-! The actual Frenet velocity in body variables. A differentiable proposed
coefficient may be substituted directly, with no regularity assumption on
any other coefficient or on an entire family of representing slices. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
  (F : m.interval → Jets) {n : ℕ} (hn : n ≠ 0) (i : ℕ)
include hn

theorem arc_lift {P : ℝ → Triple}
    (eq : ∀ t : ℝ, F (idx h t) n i = scale ((atTime h pin t).ρ^i/Pivot.f m)
      ((atTime h pin t).L (P t)))
    {s : ℝ} {dw : Triple} (hp : HasDerivAt P dw s) :
    arc (m.params r) F (idx h s) n i = scale ((atTime h pin s).ρ^i)
      ((atTime h pin s).L ((atTime h pin s).conn (P s) dw)) := by
  let p := atTime h pin s
  let b := p.ρ^i/Pivot.f m
  obtain ⟨t,u,v⟩ := triple_rates (dL_rate h pin hp)
  have t₁ := scalar_time h (G:=fun z => (F z n i).1)
    (fun z => congrArg Prod.fst (eq z)) (t.const_mul b)
  have u₁ := scalar_time h (G:=fun z => (F z n i).2.1)
    (fun z => congrArg (fun a => a.2.1) (eq z)) (u.const_mul b)
  have v₁ := scalar_time h (G:=fun z => (F z n i).2.2)
    (fun z => congrArg (fun a => a.2.2) (eq z)) (v.const_mul b)
  obtain ⟨k,τ⟩ := arc_frame h pin r s
  have D : (m.params r).D = m.D := rfl
  have hf := (Pivot.scale_pos m).ne'
  rw [← (atTime h pin s).conn_check]
  simp only [arc,if_neg hn,D,t₁,u₁,v₁,k,τ,eq s,scale,Prod.mk.injEq,b,p]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem arc_rule {s : ℝ} {dw : Triple}
    (hp : HasDerivAt (fun t => (atTime h pin t).lower (Pivot.f m) (F (idx h t)) n i) dw s) :
    (atTime h pin s).lower 1 (arc (m.params r) F (idx h s)) n i =
      (atTime h pin s).conn ((atTime h pin s).lower (Pivot.f m) (F (idx h s)) n i) dw := by
  let P := fun t => (atTime h pin t).lower (Pivot.f m) (F (idx h t)) n i
  have eq (t : ℝ) : F (idx h t) n i =
      scale ((atTime h pin t).ρ^i/Pivot.f m) ((atTime h pin t).L (P t)) :=
    ((atTime h pin t).slot_recover _ _ ((atTime h pin t).weight_ne i)).symm
  rw [AtPoint.lower,arc_lift h pin r F hn i eq hp]
  exact (atTime h pin s).slot_normalize _ _ ((atTime h pin s).weight_ne i)

end QSR.Integration.Ord.Lead.Perm.Body
