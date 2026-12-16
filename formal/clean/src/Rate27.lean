import RateBase27

/-! The radial velocity, modulo the first layer, is 2 B times the
accelerations contracted against the physical leading row. The factor
2 B lies in the zeroth layer. This saves one power in its derivative. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open IsLocalRing
set_option maxHeartbeats 1050000

variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j) {V : ValuationSubring F}

theorem velocity_error {v A U : F}
    (hv : v ∈ layer d k j 0) (ha : A ∈ layer d k j 0) (hu : U ∈ layer d k j 0) :
    d (A*d v+U) - A*d (d v) ∈ layer d k j 1 := by
  have eq : d (A*d v+U) - A*d (d v) = d v*d A + d U := by
    rw [Derivation.map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [eq]
  exact add_mem (mul_mem (deriv_layer d k j hv) (deriv_layer d k j ha)) (deriv_layer d k j hu)

theorem first_reduction {z : F}
    (lead : z - (f.p*d (d k) + f.q*d (d j)) ∈ layer d k j 1) :
    f.s - 2*f.B*z ∈ layer d k j 1 := by
  have a := pair_mem d k j (le_refl 0)
  have ax : d f.x - f.A*d (d k) ∈ layer d k j 1 := by
    rw [x,f.horizontal]
    exact velocity_error a.1 f.hA f.hU
  have ay : d f.y - f.B*d (d j) ∈ layer d k j 1 := by
    rw [y,f.vertical]
    exact velocity_error a.2 f.hB f.hV
  have eq : f.s - 2*f.B*z =
      2*(f.x*(d f.x - f.A*d (d k)) + f.y*(d f.y - f.B*d (d j)) -
        f.B*(z - (f.p*d (d k)+f.q*d (d j)))) := by
    have cross : f.A*f.x = f.B*f.p := f.cross
    simp only [s,N,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul]
    unfold y
    linear_combination 2*d (d k)*cross
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  rw [eq]
  exact mul_mem two (sub_mem (add_mem (mul_mem f.xy_mem.1 ax) (mul_mem f.xy_mem.2 ay))
    (mul_mem (layers_mono d k j (show 0 ≤ 1 by decide) f.hB) lead))

theorem scaled_radial (EV : ∀ x ∈ layer d k j 1, x ∈ V) (c : Scale V f.s f.m)
    {z : F} (lead : z - (f.p*d (d k) + f.q*d (d j)) ∈ layer d k j 1)
    (rate : (c.e:F)*d z ∈ V) : (c.e:F)*d f.s ∈ V := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have er := f.first_reduction lead
  have two : (2:F) ∈ layer d k j 0 := by simpa using (layer d k j 0).natCast_mem 2
  have b0 := mul_mem two f.hB
  have b1 := layers_mono d k j (show 0 ≤ 1 by decide) b0
  have nz : 2*f.B ≠ 0 := mul_ne_zero two_ne_zero f.neB
  have ez : (c.e:F)*z ∈ V := by
    have s : (c.e:F)*f.s ∈ V := by rw [← c.first]; exact c.s.property
    have eq : (c.e:F)*z =
        ((c.e:F)*f.s - (c.e:F)*(f.s - 2*f.B*z))*(2*f.B)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (eq_div_iff nz).mpr
      ring
    rw [eq]
    exact mul_mem (sub_mem s (mul_mem c.e.property (EV _ er))) (EV _ (inv_mem b1))
  have eq : (c.e:F)*d f.s =
      (c.e:F)*d (f.s - 2*f.B*z) + ((2*f.B)*((c.e:F)*d z) + ((c.e:F)*z)*d (2*f.B)) := by
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [eq]
  exact add_mem (f.scaled_base EV c _ er) (add_mem (mul_mem (EV _ b1) rate)
    (mul_mem ez (EV _ (deriv_layer d k j b0))))

theorem scaled_small (c : Scale V f.s f.m) (h : (c.e:F)*d f.s ∈ V) :
    ∃ w : V, (w:F) = (c.e:F)^2*d f.s ∧ residue V w = 0 := by
  let b : V := ⟨(c.e:F)*d f.s,h⟩
  refine ⟨c.e*b,?_,?_⟩
  · change (c.e:F)*((c.e:F)*d f.s) = _
    rw [pow_two,mul_assoc]
  · rw [map_mul,c.small,zero_mul]

end QSR.Integration.Ord.AxisField.Fiber
