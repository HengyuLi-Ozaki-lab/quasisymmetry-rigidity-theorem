import DCFluxCut

/-! Orient the stopping level by its signed displacement from the axis.
On the high-weight side the only transition of the cutoff is in an open
zero germ of the corrected variation. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target QSR.GradedFront
open QSR.Rotation QSR.RotationVariation QSR.FrontCramer
open Set Filter Metric
open scoped ContDiff Topology

variable {Ω Z : Set V} {B : Target.Field} {p ψ : Scalar}
  {a o w x : V} {α r l : ℝ} {q : Smooth}

def orientation (ψ : Scalar) (w : V) (α : ℝ) : ℝ := if 0 ≤ ψ w-α then 1 else -1

theorem two_signs (ψ : Scalar) (w : V) (α : ℝ) :
    orientation ψ w α = 1 ∨ orientation ψ w α = -1 := by
  unfold orientation
  split <;> simp

theorem signed_abs (ψ : Scalar) (w : V) (α t : ℝ) :
    |orientation ψ w α * t| = |t| := by
  rcases two_signs ψ w α with h|h <;> simp [h]

theorem split_level (side : LowerSide Ω B ψ a o α w) (small : r < |ψ w - α|)
    (hx : x ∈ band Ω ψ w r) :
    |ψ x - α| - |ψ w - α| = orientation ψ w α * (ψ x - ψ w) := by
  obtain ⟨e,sign,hp,rel⟩ := FrontCoordinates.ActualChart.oriented_levels side.away
  have eo : e = orientation ψ w α := by
    unfold orientation
    rcases sign with h | h <;> rw [h] at hp ⊢ <;> split <;> linarith
  have eq := rel (ψ x - ψ w) (hx.2.trans_lt small)
  rw [show ψ w + (ψ x - ψ w) = ψ x by ring,eo] at eq
  exact eq

theorem corrected_inner (ho : Domain Ω) (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (side : LowerSide Ω B ψ a o α w) (small : r < |ψ w - α|)
    (inside : band Ω ψ w r ⊆ Ω) (hx : x ∈ band Ω ψ w r)
    (negative : orientation ψ w α * (ψ x - ψ w) < 0) :
    corrected (K a o) B p =ᶠ[𝓝 x] 0 := by
  have inner := sub_neg.mp ((split_level side small hx).trans_lt negative)
  have reg := regular_band side small hx
  filter_upwards [side.lower x hx.1 inner,forward_rotation ho he hf (inside hx) reg a o]
    with y h f using f h.1 h.2

def baseline (l r : ℝ) := Real.exp (-l * (r/2))
def gain (l r : ℝ) := 2*(Real.exp (-l * (r/4)) - baseline l r)

theorem gain_positive (hl : 0 < l) (hr : 0 < r) : 0 < gain l r := by
  unfold gain baseline
  apply mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_exp.mpr _))
  nlinarith

theorem gain_inner (ho : Domain Ω) (hf : Flux Ω B p ψ) (α : ℝ)
    (hl : 0 < l) (hr : 0 < r) (inside : band Ω ψ w r ⊆ Ω) (inc : band Ω ψ w r ⊆ Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l * (orientation ψ w α * (ψ x - ψ w))))
    (hx : x ∈ strip Ω ψ w (r/4)) :
    fluxCut ho hf hr inside x = 1 ∧ gain l r ≤ tag q (baseline l r) x := by
  have h := strip_band (show r/4 ≤ r by linarith) hx
  have hs : x ∈ strip Ω ψ w (r/2) := ⟨hx.1, hx.2.trans (by linarith)⟩
  refine ⟨(cut_one ho hf hr hs).self_of_nhds,?_⟩
  unfold gain tag
  rw [phase x (inc h)]
  have ub : orientation ψ w α * (ψ x - ψ w) ≤ r/4 :=
    (le_abs_self _).trans ((signed_abs ψ w α _).trans_le hx.2.le)
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ub (by linarith))) le_rfl) (by norm_num)

theorem high_germ (ho : Domain Ω) (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (side : LowerSide Ω B ψ a o α w) (small : r < |ψ w-α|) (hl : 0 < l) (hr : 0 < r)
    (inside : band Ω ψ w r ⊆ Ω) (inc : band Ω ψ w r ⊆ Z)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l * (orientation ψ w α * (ψ x - ψ w))))
    (hx : x ∈ band Ω ψ w r) (high : baseline l r < q x) :
    ((fluxCut ho hf hr inside).value =ᶠ[𝓝 x] fun _ => fluxCut ho hf hr inside x) ∨
      (corrected (K a o) B p =ᶠ[𝓝 x] 0) := by
  rcases lt_or_ge (orientation ψ w α * (ψ x - ψ w)) 0 with lower | outer
  · exact .inr (corrected_inner ho he hf side small inside hx lower)
  rw [baseline,phase x (inc hx),Real.exp_lt_exp] at high
  have close : |ψ x - ψ w| < r/2 := by
    rw [← signed_abs ψ w α (ψ x - ψ w),abs_of_nonneg outer]
    by_contra! bad
    exact not_le.mpr high (mul_le_mul_of_nonpos_left bad (by linarith))
  have local_one := cut_one ho hf hr (show x ∈ strip Ω ψ w (r/2) from ⟨inside hx,close⟩)
  left
  exact local_one.trans (Eventually.of_forall fun _ => local_one.self_of_nhds.symm)

end QSR.DC
