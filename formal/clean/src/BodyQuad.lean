import BodyQuadScale

/-! The quadratic jet actually computed from a permanent mark gives
the normalized quadratic displacement used in the twist computation.
All three formulas include both choices of label orientation. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (ent : Entry m r) (s : ℝ)
include ent

theorem quad :
    let F := (atTime h pin s).lower (Pivot.f m) (fun _ i => posVec (qpos m r) (idx h s) i)
    F 2 0 = quad₀ (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) ∧
    F 2 1 = quad₁ (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) ∧
    F 2 2 = quad₂ (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) := by
  let s' := s/Pivot.f m
  let k := Pivot.k m s'
  let d := deriv (Pivot.k m) s'
  let f := Pivot.f m
  let σ := Pivot.orient m
  have cc : Pivot.c m = -(σ*m.a/f^3) := by
    rw [show σ*m.a/f^3 = -Pivot.c m from (Pivot.scale_data m).2.1,neg_neg]
  obtain ⟨q0,q1,q2⟩ := raw_quads h pin r ent (idx h s)
  dsimp only
  change frameBack k d f σ (Pivot.c m) 0 (posVec (qpos m r) (idx h s) 0) = _ ∧
    frameBack k d f σ (Pivot.c m) 1 (posVec (qpos m r) (idx h s) 1) = _ ∧
    frameBack k d f σ (Pivot.c m) 2 (posVec (qpos m r) (idx h s) 2) = _
  rw [q0,q1,q2,cc,Pivot.M,← Pivot.conserved h pin.singular s']
  exact quad_scale (par m r) k d f σ m.a_ne (Pivot.positive h s').ne' (Pivot.scale_pos m).ne'
    (Pivot.scale_data m).1 (Pivot.scale_sq m) ent.2.1

theorem quad0 :
    (atTime h pin s).lower (Pivot.f m) (fun _ i => posVec (qpos m r) (idx h s) i) 2 0 =
      quad₀ (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) :=
  (quad h pin r ent s).1

theorem quad1 :
    (atTime h pin s).lower (Pivot.f m) (fun _ i => posVec (qpos m r) (idx h s) i) 2 1 =
      quad₁ (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) :=
  (quad h pin r ent s).2.1

theorem quad2 :
    (atTime h pin s).lower (Pivot.f m) (fun _ i => posVec (qpos m r) (idx h s) i) 2 2 =
      quad₂ (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s) :=
  (quad h pin r ent s).2.2

end QSR.Integration.Ord.Lead.Perm.Body
