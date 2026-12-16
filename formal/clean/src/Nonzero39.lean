import Assembly35

/-! The base-field factor N/z+z cannot vanish at an angular pole with
regular radial speed. Reduction is injective on the whole first layer,
so differentiation takes place in F before the valuation is used. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1200000
variable {F : Type*} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

theorem nonzero_at_pole {O : ValuationSubring F} (EV : ∀ x ∈ layer d k j 1, x ∈ O)
    (hs : f.s ∈ O) (hm : f.m ∉ O) :
    let N := reduceBase EV ⟨f.N,f.Nz_mem.1⟩
    let z := reduceBase EV ⟨f.z,f.Nz_mem.2⟩
    N/z+z ≠ 0 := by
  let n : layer d k j 1 := ⟨f.N,f.Nz_mem.1⟩
  let w : layer d k j 1 := ⟨f.z,f.Nz_mem.2⟩
  intro _ _ zero
  have e : n/w+w = 0 := by
    apply (reduceBase EV).injective
    rw [map_add,map_div₀,map_zero]
    exact zero
  have r : f.N/f.z + f.z = 0 := congrArg Subtype.val e
  have eq : f.N = -f.z*f.z := (div_eq_iff f.z_ne).mp (eq_neg_of_add_eq_zero_left r)
  have ds : f.s = f.m*(2*f.N) := by
    rw [s,eq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_neg,f.dz]
    ring
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  apply hm
  rw [show f.m = f.s/(2*f.N) from
    (eq_div_iff (mul_ne_zero two_ne_zero f.N_ne)).mpr ds.symm,div_eq_mul_inv]
  exact mul_mem hs (EV _ (inv_mem (mul_mem two f.Nz_mem.1)))

end QSR.Integration.Ord.AxisField.Fiber
