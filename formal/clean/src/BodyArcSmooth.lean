import BodyArc

/-! Nonconstant coefficients in a common moving chart are differentiable
in normalized arclength. Pointwise choices of unrelated charts would not
supply the identity of functions used in this proof. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor (Agree vecCoeff)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (pin : Pivot.PinneyCase m)

theorem lower_diff {F : m.interval → Jets} {s : ℝ} {n i : ℕ}
    (d : DifferentiableAt ℝ (fun t => F (idx h t) n i) s) :
    DifferentiableAt ℝ
      (fun t => (atTime h pin t).lower (Pivot.f m) (F (idx h t)) n i) s := by
  let p := atTime h pin s
  let b := Pivot.f m / p.ρ^i
  have x := (x_rate h pin s).differentiableAt
  have y := (y_rate h pin s).differentiableAt
  have v := (((d.snd.snd.const_mul p.σ).add ((y.mul d.snd.fst).div_const p.c)).div x p.hx.ne')
  exact (d.fst.const_mul b).prodMk (((x.mul d.snd.fst).const_mul b).prodMk (v.const_mul b))

theorem lower_smooth (r : Remaining) (F : m.interval → Jets)
    {A : ℝ → Axes} {H : QSR.Physical.Z → V}
    (g : ∀ t : m.interval, Moving.Germ H t.val)
    (rot : ∀ t : m.interval, Moving.FrenetAt A t.val ((m.params r).k t) ((m.params r).τ t))
    (eq : ∀ t : m.interval, Agree 4 (vecCoeff (disp (A t.val) H t.val)) (F t))
    (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) (i : ℕ) :
    DifferentiableAt ℝ
      (fun t => (atTime h pin t).lower (Pivot.f m) (F (idx h t)) n i) s := by
  apply lower_diff
  let W := fun t => vecCoeff (disp (A t) H t) n i
  let T := fun t : ℝ => t / Pivot.f m
  have dw : DifferentiableAt ℝ W (T s) :=
    (Moving.mixed_coefficient (g (idx h s)) (rot (idx h s)) (Nat.ne_of_gt hn) i).differentiableAt
  have same : (fun t => F (idx h t) n i) = W ∘ T :=
    funext fun t => (eq (idx h t) n hn4 i).symm
  rw [same]
  exact dw.comp s (differentiableAt_id.div_const _)

theorem lower_of_slices (F : m.interval → Jets) {p : Scalar} {r : Remaining}
    {l : Fin 5 → ℝ} {c q : ℝ} {P C : ℝ → ℝ} {A : ℝ → Axes} {H : QSR.Physical.Z → V}
    (slices : ∀ t, Moving.Slice m u p r l c q P C A H t)
    (eq : ∀ t : m.interval, Agree 4 (vecCoeff (disp (A t.val) H t.val)) (F t))
    (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) (i : ℕ) :
    DifferentiableAt ℝ
      (fun t => (atTime h pin t).lower (Pivot.f m) (F (idx h t)) n i) s :=
  lower_smooth h pin r F (fun t => (slices t).smooth) (fun t => (slices t).frenet)
    eq s n hn hn4 i

end QSR.Integration.Ord.Lead.Perm.Body
