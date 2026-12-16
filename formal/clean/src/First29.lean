import Weight29

/-! The differential filtration on the complex chart. Denominators in
the first layer remain in the coefficient field. The radial improvement
uses the actual leading linear combination, independently of D ell. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber

variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem first_weight (x : F) (hx : x ∈ layer d k j 1) : f.W 1 (d x) := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have lo : IntermediateField.adjoin ℂ f.first ≤ layer d k j 1 := f.first_eq.ge
  rw [f.first_eq] at hx
  refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => f.W 1 (d x))
    ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    have t := pair_mem d k j (le_refl 1)
    simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact W.of_mem t.1
    · exact W.of_mem t.2
    · exact W.rad
    · rw [f.dz]
      exact W.turn.right f.Nz_mem.2
  · intro a
    rw [Derivation.map_algebraMap]
    exact W.of_mem (zero_mem _)
  · intro a b _ _ da db
    rw [Derivation.map_add]
    exact da.add db
  · intro a ha da
    by_cases z : a = 0
    · rw [z,inv_zero,Derivation.map_zero]
      exact W.of_mem (zero_mem _)
    rw [← one_div,deriv_div d _ _ z,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
    exact da.neg.div (pow_mem (lo ha) 2)
  · intro a b ha hb da db
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (W.left (lo ha) db).add (W.left (lo hb) da)

theorem radial_weight {z : F} (lead : z - (f.p*d (d k) + f.q*d (d j)) ∈ layer d k j 1)
    (rate : f.W 1 (d z)) : f.W 1 (d f.s) := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have er := f.first_reduction lead
  have two : (2:F) ∈ layer d k j 0 := by simpa using (layer d k j 0).natCast_mem 2
  have b0 := mul_mem two f.hB
  have b1 := layers_mono d k j (show 0 ≤ 1 by decide) b0
  have nz : 2*f.B ≠ 0 := mul_ne_zero two_ne_zero f.neB
  have wz : f.W 1 z := by
    have eq : z = (f.s - (f.s - 2*f.B*z))/(2*f.B) := by
      apply (eq_div_iff nz).mpr
      ring
    rw [eq]
    exact (W.rad.sub (W.of_mem er)).div b1
  have eq : d f.s = d (f.s - 2*f.B*z) + (2*f.B*d z + z*d (2*f.B)) := by
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [eq]
  exact (f.first_weight _ er).add ((W.left b1 rate).add (wz.right (deriv_layer d k j b0)))

theorem W.rate {f : Fiber d k j} {a : ℕ} {x : F} (hx : f.W a x)
    (rs : f.W 1 (d f.s)) (rl : f.W 3 (d f.ell)) : f.W (a+1) (d x) := by
  induction hx with
  | base mem => exact f.first_weight _ mem
  | rad => exact rs.up (by decide)
  | turn => exact W.jerk
  | jerk => exact rl
  | up _ le ih => exact ih.up (Nat.add_le_add_right le 1)
  | add _ _ da db => rw [Derivation.map_add]; exact da.add db
  | mul hx hy da db =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact W.add (by simpa only [Nat.add_assoc] using hx.mul db)
      (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hy.mul da)

end QSR.Integration.Ord.AxisField.Fiber
