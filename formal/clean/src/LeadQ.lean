import LeadSecond

/-! The entire quadratic position as a smooth scalar function of the
two-jet. The missing pure binormal coefficient is included. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def qpos (m : Mark Ω B Ψ) (r : Remaining) :=
  jet2 (frame (m.params r)) (completeLayers (m.params r))

theorem sm_middle {c : Coeff} {y : Low} (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    ContDiffAt ℝ ∞ (middle c) y := by
  have m := sm_M (c:=c) hk
  have h := sm_k (y:=y)
  unfold middle
  fun_prop (disch := simp [hk,ha])

variable (r : Remaining) (h : Ready u m) (s : m.interval)

theorem qeq (m : Mark Ω B Ψ) :
    qpos m r = {pos2 m r with h := fun s =>
      (ry (m.params r) s + mixed (scalarFrame (m.params r)) (pos2 m r) s) /
        (2*m.a*(m.params r).k s)} := by
  obtain ⟨eg,ef⟩ := remove_convolutions (m.params r)
    (fun y => by change m.D 0 y = 0; simpa using m.D_restrict (fun _ => (0:ℝ)) y)
    (fun y => (m.k_pos r y).ne')
  unfold qpos jet2
  rw [eg,ef]
  have eq (f : Frame ℝ m.interval) (g : Lower ℝ m.interval 2) :
      solve f g = {partialSolve f g with h := h0 f g} := by
    rw [← h0_eq]
    rfl
  rw [eq]
  rfl

include h

theorem qh : (qpos m r).h s = middle (par m r) (low m s.val) := by
  rw [qeq]
  simp only [value_mixed r h s]
  rfl

theorem qhD : (m.params r).D ((qpos m r).h) s = vel m (middle (par m r)) s.val :=
  arcD (qh r h) s (rate h s.val (sm_middle m.a_ne (Pivot.positive h s.val).ne'))

theorem qhRate :
    let c := par m r
    let y := low m s.val
    vel m (pre c) s + 2*k y*vel m (middle c) s.val =
    R m r s.val - (xr c y + x₀ c y) - 2*(2*c.a*k y*j y-d y)*middle c y := by
  have h₀ := comboH (c:=par m r) h s.val m.a_ne
  have h' := rate h s.val (sm_middle (c:=par m r) m.a_ne (Pivot.positive h s.val).ne')
  rw [h'.deriv] at h₀
  rw [actual_R m r s,scalar_derivative r h s]
  dsimp only [remainder] at h₀ ⊢
  linarith only [h₀]

theorem qvRate (c : Coeff) :
    let y := low m s.val
    vel m (v₁ c) s.val = -k y^2*(vel m (u₁ c) s.val - j y*2*vel m (u₂ c) s.val)/2 -
      k y*d y*(u₁ c y-j y*2*u₂ c y) + k y^2*e y*u₂ c y := by
  have hk : k (low m s.val) ≠ 0 := (Pivot.positive h s.val).ne'
  obtain ⟨K,J,_,_⟩ := components h s.val
  have x := rate h s.val (sm_u₁ (c:=c) hk)
  have y := rate h s.val (sm_u₂ (c:=c) hk)
  have z := rate h s.val (sm_v₁ (c:=c) hk)
  have a := (((K.pow 2).neg.mul (x.sub ((J.mul_const 2).mul y))).div_const 2)
  dsimp only
  rw [z.unique a]
  norm_num
  ring

end QSR.Integration.Ord.Lead
