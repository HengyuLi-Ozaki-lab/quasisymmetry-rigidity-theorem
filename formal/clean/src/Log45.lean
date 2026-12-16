import Assembly44

/-! Removing the exact angular primitive leaves a nonzero constant coefficient.
All equalities take place in the ambient differential field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {d : Derivation ℂ F F}
    {k j : F} (f : Fiber d k j)

noncomputable def hub : IntermediateField ℂ F := IntermediateField.adjoin ℂ ({k,j,f.N} : Set F)

omit [CharZero F] in
theorem hub_le {S : IntermediateField ℂ F} :
    f.hub ≤ S ↔ k ∈ S ∧ j ∈ S ∧ f.N ∈ S := by
  simp [hub, IntermediateField.adjoin_le_iff, Set.insert_subset_iff]

omit [CharZero F] in
theorem hub_first : f.hub ≤ layer d k j 1 :=
  f.hub_le.mpr ⟨(pair_mem d k j (show 0 ≤ 1 by decide)).1,
    (pair_mem d k j (show 0 ≤ 1 by decide)).2,f.Nz_mem.1⟩

theorem hub_rate (x : F) (hx : x ∈ f.hub) : d x ∈ f.radialField := by
  refine deriv_span (d:=d) (f.hub_first.trans f.first_radial) ?_ hx
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact f.first_radial (pair_mem d _ j (le_refl 1)).1
  · exact f.first_radial (pair_mem d k _ (le_refl 1)).2
  · exact f.s_radial

private theorem radial_mem {n : ℕ} {x : F} (h : f.Cut n x) (hn : n = 0) :
    x ∈ f.radialField := by
  induction h with
  | low e => rw [hn] at e; exact f.first_radial e.base_mem
  | slope e => rw [hn] at e; exact mul_mem f.s_radial (f.first_radial e.base_mem)
  | angle e => omega
  | add _ _ ih ik => exact add_mem (ih hn) (ik hn)

noncomputable def turnShift (u v : F) :=
    (4*f.N*u-v)*f.z + (4*f.N*u-v)*(f.N/f.z) + 0
noncomputable def turnScale (u : F) := 8*ii F*f.N*u
noncomputable def turnTime (u v : F) := (f.s-f.turnShift u v)/f.turnScale u

theorem shift_data {u v : F}
    (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0) (un : u ≠ 0) :
    f.turnShift u v ∈ layer d k j 1 ∧ f.Still (f.turnScale u) ∧ f.turnScale u ≠ 0 ∧
    f.Cut 0 (d (f.turnShift u v) - (f.D1 u v - f.turnScale u)*f.m) := by
  have four : f.Still 4 := f.stable (by simpa using (layer d k j 0).natCast_mem 4)
  have eight : f.Still 8 := f.stable (by simpa using (layer d k j 0).natCast_mem 8)
  have w := ((four.mul f.fixed_N).mul (f.stable hu)).sub (f.stable hv)
  have inz : ii F ≠ 0 := by
    intro e
    have a := ii_square F
    rw [e,zero_mul] at a
    exact one_ne_zero (neg_eq_zero.mp a.symm)
  refine ⟨add_mem (add_mem (mul_mem w.1 f.Nz_mem.2)
    (mul_mem w.1 (div_mem f.Nz_mem.1 f.Nz_mem.2))) (zero_mem _),
    ((eight.mul (f.stable (ii_mem _))).mul f.fixed_N).mul (f.stable hu),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) inz) f.N_ne) un,?_⟩
  convert f.linear_rate w w (f.stable (zero_mem _)) using 1
  unfold turnShift D1 turnScale
  ring

theorem time_data {u v : F}
    (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0) (un : u ≠ 0)
    (rd : f.Cut 0 (d f.s - f.D1 u v*f.m)) :
    f.turnTime u v ∈ f.radialField ∧ d (f.turnTime u v) - f.m ∈ f.radialField := by
  obtain ⟨sx,sc,nz,a⟩ := f.shift_data hu hv un
  have lo := f.first_radial
  have tx := div_mem (sub_mem f.s_radial (lo sx)) (lo sc.1)
  have mid : f.Cut 0 (d (f.s - f.turnShift u v) - f.turnScale u * f.m) := by
    convert rd.sub a using 1
    rw [map_sub]
    ring
  refine ⟨tx,?_⟩
  have top := f.radial_mem mid rfl
  have b := f.radial_mem sc.2 rfl
  have idn : f.turnTime u v*f.turnScale u = f.s-f.turnShift u v := div_mul_cancel₀ _ nz
  rw [← idn,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at top
  have rest := sub_mem top (mul_mem tx b)
  change _ + _ - _ - f.turnTime u v * _ ∈ _ at rest
  have eq : f.turnTime u v*d (f.turnScale u) + f.turnScale u*d (f.turnTime u v) -
      f.turnScale u*f.m - f.turnTime u v*d (f.turnScale u) =
      f.turnScale u*(d (f.turnTime u v)-f.m) := by ring
  rw [eq] at rest
  simpa only [mul_div_cancel_left₀ _ nz] using div_mem rest (lo sc.1)

end QSR.Integration.Ord.AxisField.Fiber
