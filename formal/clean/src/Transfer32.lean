import Assembly31

/-! Recover the derivative of a polynomial from a primitive with smaller
remainder. The multiplier belongs to the zeroth layer, not just W zero. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem recover_derivative (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell))
    {Q c t : F} (hc : c ∈ layer d k j 0) (hn : c ≠ 0)
    (dq : f.W 3 (d Q)) (wt : f.W 3 t) (low : f.W 2 (Q+c*t)) :
    f.W 3 (d t) := by
  have h := low.rate ds dl
  rw [Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
  have h' := ((h.sub dq).sub (wt.right (deriv_layer d k j hc))).div
    (layers_mono d k j (show 0 ≤ 1 by decide) hc)
  rwa [add_sub_cancel_left,add_sub_cancel_right,mul_div_cancel_left₀ _ hn] at h'

theorem shift_lower {b : ℕ} {p q : F} (diff : f.W b (p-q)) :
    f.W b p ↔ f.W b q := by
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub diff
  · intro h
    simpa only [sub_add_cancel] using diff.add h

theorem scale_lower {b : ℕ} {p u : F} (hu : u ∈ layer d k j 1) (hn : u ≠ 0) :
    f.W b (u*p) ↔ f.W b p := by
  refine ⟨fun h => ?_,W.left hu⟩
  simpa only [mul_div_cancel_left₀ _ hn] using h.div hu

end QSR.Integration.Ord.AxisField.Fiber
