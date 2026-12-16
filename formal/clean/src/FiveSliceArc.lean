import FiveSlice

/-! The actual jets in the scaled body frame, with no transverse truncation.
The normalized velocity is the connection derivative in each positive degree.
Degree zero is governed by the center path. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor (Agree vecCoeff vec_support vec_origin)

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {l : Fin 5 → ℝ} {c q : ℝ} {P C : ℝ → ℝ}
  {A : ℝ → Axes} {H : Physical.Z → V}

theorem Moving.Slice.full_velocity {s : m.interval} (a : Moving.Slice m u p r l c q P C A H s) :
    vecCoeff (Physical.vel (A s.val) H s.val) =
      arc (m.params r) (fun i => vecCoeff (disp (A i.val) H i.val)) s := by
  funext n j
  exact Moving.velocity (d:=n) (m:=m) (r:=r) (A:=A) (F:=H)
    (H:=fun i => vecCoeff (disp (A i.val) H i.val))
    (fun _ => Agree.refl _ _) s a.smooth a.frenet a.tangent n le_rfl j

namespace Ord.Lead.Perm.Body

variable (h : Ready u m) (pin : Pivot.PinneyCase m)

def liveF (A : ℝ → Axes) (H : Physical.Z → V) (s : ℝ) : Jets :=
  (atTime h pin s).lower (Pivot.f m) (vecCoeff (disp (A (idx h s).val) H (idx h s).val))

def liveV (A : ℝ → Axes) (H : Physical.Z → V) (s : ℝ) : Jets :=
  (atTime h pin s).lower 1 (vecCoeff (Physical.vel (A (idx h s).val) H (idx h s).val))

def liveB (A : ℝ → Axes) (H : Physical.Z → V) (B : Target.Field) (q : ℝ) (s : ℝ) : Jets :=
  (atTime h pin s).lower 1 (vecCoeff (Physical.mag (A (idx h s).val) B q H (idx h s).val))

theorem live_diff (slices : ∀ t, Moving.Slice m u p r l c q P C A H t)
    (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    DifferentiableAt ℝ (fun t => liveF h pin A H t n i) s := by
  apply lower_diff h pin (F:=fun t => vecCoeff (disp (A t.val) H t.val))
  let W := fun t => vecCoeff (disp (A t) H t) n i
  have a := slices (idx h s)
  have dw : DifferentiableAt ℝ W (s / Pivot.f m) :=
    (Moving.mixed_coefficient a.smooth a.frenet (Nat.ne_of_gt hn) i).differentiableAt
  exact dw.comp s ((differentiableAt_id (𝕜:=ℝ) (x:=s)).div_const _)

theorem live_vel (slices : ∀ t, Moving.Slice m u p r l c q P C A H t)
    (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    liveV h pin A H s n i = (atTime h pin s).conn (liveF h pin A H s n i)
      (deriv (fun t => liveF h pin A H t n i) s) := by
  rw [liveV,(slices (idx h s)).full_velocity]
  exact arc_rule h pin r (fun t => vecCoeff (disp (A t.val) H t.val)) (Nat.ne_of_gt hn) i
    (live_diff h pin slices s n hn i).hasDerivAt

theorem live_support (A : ℝ → Axes) (H : Physical.Z → V) (q : ℝ)
    (s : ℝ) (n j : ℕ) (hj : n < j) :
    liveF h pin A H s n j = 0 ∧ liveV h pin A H s n j = 0 ∧ liveB h pin A H B q s n j = 0 := by
  simp [liveF,liveV,liveB,AtPoint.lower,vec_support _ hj,scale,AtPoint.back]

theorem live_origin (A : ℝ → Axes) (H : Physical.Z → V) (s : ℝ) (j : ℕ) :
    liveF h pin A H s 0 j = 0 := by
  cases j with
  | zero => simp [liveF,AtPoint.lower,vec_origin,disp,scale,AtPoint.back]
  | succ j => exact (live_support h pin A H 0 s 0 _ (Nat.succ_pos j)).1

theorem live_base (slices : ∀ t, Moving.Slice m u p r l c q P C A H t)
    (s : ℝ) : liveV h pin A H s 0 0 = eT := by
  simp [liveV,AtPoint.lower,vec_origin,Physical.vel,(slices (idx h s)).tangent,scale,AtPoint.back,eT]

end Ord.Lead.Perm.Body
end QSR.Integration
