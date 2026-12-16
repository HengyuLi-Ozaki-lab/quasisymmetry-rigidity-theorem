import Assembly32

/-! The affine velocity of a zeroth-layer coordinate has a single leading
term at every derivative order. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem velocity_weight (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell))
    {v : F} (hv : v ∈ layer d k j 0) (n : ℕ) : f.W n (d^[n+1] v) := by
  induction n with
  | zero => exact W.base (deriv_layer d k j hv)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.rate ds dl

theorem affine_velocity (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell))
    {A U v x : F} (ha : A ∈ layer d k j 0) (hu : U ∈ layer d k j 0)
    (hv : v ∈ layer d k j 0) (eq : x = A*d v + U) (n : ℕ) :
    f.W n (d^[n+1] x - A*d^[n+2] v) := by
  have da := deriv_layer d k j ha
  induction n with
  | zero =>
    change f.W 0 (d x - A*d (d v))
    rw [eq,Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      add_assoc,add_sub_cancel_left]
    exact W.base (add_mem (mul_mem (deriv_layer d k j hv) da) (deriv_layer d k j hu))
  | succ n ih =>
    have h := (ih.rate ds dl).add ((f.velocity_weight ds dl hv (n+1)).right da)
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,←sub_sub,sub_add_cancel] at h
    rw [Function.iterate_succ_apply' _ _ x,Function.iterate_succ_apply' _ _ v]
    exact h

end QSR.Integration.Ord.AxisField.Fiber
