import Assembly26

/-! A common first-order scale controls derivatives of the whole first
jet field. Inversion is used only inside that field. No derivation on the
valuation ring or its residue field is required. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option maxHeartbeats 1100000

variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j) {V : ValuationSubring F}

theorem scaled_span {T : Set F} {e : F}
    (lo : ∀ x ∈ IntermediateField.adjoin ℂ T, x ∈ V) (src : ∀ x ∈ T, e*d x ∈ V)
    (x : F) (hx : x ∈ IntermediateField.adjoin ℂ T) : e*d x ∈ V := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => e*d x ∈ V)
    src ?_ ?_ ?_ ?_ hx
  · intro a
    rw [Derivation.map_algebraMap,mul_zero]
    exact V.zero_mem
  · intro a b _ _ da db
    rw [Derivation.map_add,mul_add]
    exact add_mem da db
  · intro a ha da
    by_cases z : a = 0
    · rw [z,inv_zero,Derivation.map_zero,mul_zero]
      exact V.zero_mem
    rw [← one_div,deriv_div d _ _ z,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub,
      div_eq_mul_inv,← mul_assoc,mul_neg]
    exact mul_mem (neg_mem da) (lo _ (inv_mem (pow_mem ha 2)))
  · intro a b ha hb da db
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm e a,mul_left_comm e b]
    exact add_mem (mul_mem (lo _ ha) db) (mul_mem (lo _ hb) da)

theorem scaled_base (EV : ∀ x ∈ layer d k j 1, x ∈ V) (c : Scale V f.s f.m)
    (x : F) (hx : x ∈ layer d k j 1) : (c.e:F)*d x ∈ V := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have a := pair_mem d k j (le_refl 1)
  rw [f.first_eq] at hx
  refine scaled_span (d:=d) (V:=V) (e:=(c.e:F)) ?_ ?_ x hx
  · rwa [← f.first_eq]
  intro y hy
  simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact mul_mem c.e.property (EV _ a.1)
  · exact mul_mem c.e.property (EV _ a.2)
  · change (c.e:F)*f.s ∈ V
    rw [← c.first]
    exact c.s.property
  · rw [f.dz,← mul_assoc,← c.second]
    exact mul_mem c.m.property (EV _ f.Nz_mem.2)

end QSR.Integration.Ord.AxisField.Fiber
