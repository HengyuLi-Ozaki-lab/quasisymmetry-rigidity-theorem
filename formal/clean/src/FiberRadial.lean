import FiberTower

/-! Twice differentiating the squared radius recovers the leading R
combination. Only the first equation is needed for this elimination. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k h : F}

theorem acceleration {v A U : F}
    (hv : v ∈ layer d k h 0) (ha : A ∈ layer d k h 0) (hu : U ∈ layer d k h 0) :
    d (d (A*d v + U)) - A*d^[3] v ∈ layer d k h 2 := by
  have t : d A * d v + d U ∈ layer d k h 1 :=
    add_mem (mul_mem (deriv_layer d k h ha) (deriv_layer d k h hv)) (deriv_layer d k h hu)
  have z : d (A*d v + U) = A*d (d v) + (d A * d v + d U) := by
    rw [Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  have eq : d (d (A*d v + U)) - A*d^[3] v =
      d (d v) * d A + d (d A * d v + d U) := by
    rw [z,Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    change A*d (d (d v)) + d (d v)*d A + _ - A*d (d (d v)) = _
    ring
  rw [eq]
  exact add_mem (mul_mem (deriv_layer d k h (deriv_layer d k h hv))
    ((layers_mono d k h (show 1 ≤ 2 by decide)) (deriv_layer d k h ha))) (deriv_layer d k h t)

variable (f : Fiber d k h)

theorem radial_formula :
    d f.s = 2 * (d f.x*d f.x + d f.y*d f.y +
      f.x * (d (d f.x) - f.A*d^[3] k) + f.y * (d (d f.y) - f.B*d^[3] h) +
      f.B * (f.p*d^[3] k + f.q*d^[3] h)) := by
  have ds : f.s = f.x*d f.x + f.x*d f.x + (f.y*d f.y + f.y*d f.y) := by
    simp only [s,N,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul]
  rw [ds]
  simp only [Derivation.map_add,Derivation.leibniz,smul_eq_mul]
  have cx : f.A*f.x = f.B*f.p := f.cross
  unfold y
  linear_combination 2*d^[3] k*cx

theorem radial (row : f.p*d^[3] k + f.q*d^[3] h ∈ layer d k h 2) :
    d f.s ∈ layer d k h 2 := by
  have mem := pair_mem d k h (le_refl 0)
  have ax : d (d f.x) - f.A*d^[3] k ∈ layer d k h 2 := by
    rw [x,f.horizontal]
    exact acceleration mem.1 f.hA f.hU
  have ay : d (d f.y) - f.B*d^[3] h ∈ layer d k h 2 := by
    rw [y,f.vertical]
    exact acceleration mem.2 f.hB f.hV
  have dx := deriv_layer d k h f.xy_mem.1
  have dy := deriv_layer d k h f.xy_mem.2
  have le := layers_mono d k h (show 1 ≤ 2 by decide)
  have tw : (2:F) ∈ layer d k h 2 := by simpa using (layer d k h 2).natCast_mem 2
  rw [f.radial_formula]
  exact mul_mem tw (add_mem (add_mem (add_mem (add_mem (mul_mem dx dx) (mul_mem dy dy))
    (mul_mem (le f.xy_mem.1) ax)) (mul_mem (le f.xy_mem.2) ay))
    (mul_mem ((layers_mono d k h (show 0 ≤ 2 by decide)) f.hB) row))

theorem third_eq [CharZero F] (row : f.p*d^[3] k + f.q*d^[3] h ∈ layer d k h 2) :
    layer d k h 3 = IntermediateField.adjoin ℂ f.third :=
  f.third_of_radial (f.radial row)

end QSR.Integration.Ord.AxisField.Fiber
