import Assembly30

/-! Recovering the third angular derivative after Cramer elimination.
Only the nonzero complex coordinate is divided out in this step. -/
noncomputable section
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1500000
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

theorem angular_piece (r1 : ∀ {x}, f.W 1 x → f.W 2 (d x)) {A U v : F}
    (ha : A ∈ layer d k j 0) (hu : U ∈ layer d k j 0) (hv : v ∈ layer d k j 0)
    (fourth : f.W 3 (d^[4] v)) : f.W 3 (d (d (d (A*d v + U)))) := by
  have third (x:F) (hx:x∈layer d k j 0) : f.W 2 (d (d (d x))) :=
    r1 (f.first_weight _ (deriv_layer d k j hx))
  have a := deriv_layer d k j ha
  have w := deriv_layer d k j hv
  have aa := f.first_weight _ a
  have ww := f.first_weight _ w
  have a0 := layers_mono d k j (show 0 ≤ 1 by decide) ha
  have eq : d (d (d (A*d v+U))) =
      A*d (d (d (d v))) + 3*(d A*d (d (d v))) + 3*(d (d A)*d (d v)) +
      d (d (d A))*d v + d (d (d U)) := by
    simp only [Derivation.map_add,Derivation.leibniz,smul_eq_mul]
    ring
  have three : (3:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 3
  rw [eq]
  have a1 := W.left a (third v hv)
  have a2 := aa.mul ww
  have a3 := (third A ha).right w
  have u3 := third U hu
  exact ((((W.left a0 fourth).add ((W.left three a1).up (by decide))).add
    ((W.left three a2).up (by decide))).add (a3.up (by decide))).add (u3.up (by decide))

theorem angular_from_fourth (r1 : ∀ {x}, f.W 1 x → f.W 2 (d x))
    (hk : f.W 3 (d^[4] k)) (hj : f.W 3 (d^[4] j)) : f.W 3 (d f.ell) := by
  have h := pair_mem d k j (le_refl 0)
  have hx : f.W 3 (d (d (d f.x))) := by
    rw [x,f.horizontal]
    exact f.angular_piece r1 f.hA f.hU h.1 hk
  have hy : f.W 3 (d (d (d f.y))) := by
    rw [y,f.vertical]
    exact f.angular_piece r1 f.hB f.hV h.2 hj
  have ci : d (ii F) = 0 := d.map_algebraMap _
  have ze : d (d (d f.z)) = d (d (d f.x)) + ii F*d (d (d f.y)) := by
    simp only [z,Derivation.map_add,Derivation.leibniz,smul_eq_mul,ci,mul_zero,add_zero]
  have z3 : f.W 3 (d (d (d f.z))) := by
    rw [ze]
    exact hx.add (W.left (ii_mem _) hy)
  have zz : d (d (d f.z)) = (d f.ell + 3*(f.m*f.ell)+f.m*f.m*f.m)*f.z := by
    rw [f.dz]
    simp only [Derivation.map_add,Derivation.leibniz,smul_eq_mul,f.dz,ell]
    ring
  have e : d f.ell = d (d (d f.z))/f.z - (3*(f.m*f.ell)+f.m*f.m*f.m) := by
    rw [zz,mul_div_cancel_right₀ _ f.z_ne]
    ring
  have three : (3:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 3
  rw [e]
  exact (z3.div f.Nz_mem.2).sub
    ((W.left three (W.turn.mul W.jerk)).add ((W.turn.mul W.turn).mul W.turn))

theorem angular_system {p q c e X Y a b : F}
    (hp : p ∈ layer d k j 1) (hq : q ∈ layer d k j 1)
    (hc : c ∈ layer d k j 1) (he : e ∈ layer d k j 1)
    (ne : p*e-q*c ≠ 0) (ha : f.W 3 a) (hb : f.W 3 b)
    (eq : p*X+q*Y+a=0) (eq' : c*X+e*Y+b=0) : f.W 3 X ∧ f.W 3 Y := by
  have det := sub_mem (mul_mem hp he) (mul_mem hq hc)
  have ex : X=(q*b-e*a)/(p*e-q*c) := by
    apply (eq_div_iff ne).mpr
    linear_combination e*eq - q*eq'
  have ey : Y=(c*a-p*b)/(p*e-q*c) := by
    apply (eq_div_iff ne).mpr
    linear_combination p*eq' - c*eq
  rw [ex,ey]
  exact ⟨((W.left hq hb).sub (W.left he ha)).div det,
    ((W.left hc ha).sub (W.left hp hb)).div det⟩

end QSR.Integration.Ord.AxisField.Fiber
