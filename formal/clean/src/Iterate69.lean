import Pole67
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {M : IntermediateField ℂ F} {D : Derivation ℂ F F} {η : F}

omit [Algebra ℂ F] in
theorem normalize69 (a b : F) (bad : a ∉ O ∨ b ∉ O) :
    ∃ η : F, η ≠ 0 ∧ Reduces O η 0 ∧ η*a ∈ O ∧ η*b ∈ O ∧
      ((η = a⁻¹ ∧ η*a = 1) ∨ (η = b⁻¹ ∧ η*b = 1)) := by
  have pivot {x y : F} (hx : x ∉ O) (hy : y/x ∈ O) :
      x⁻¹ ≠ 0 ∧ Reduces O x⁻¹ 0 ∧ x⁻¹*x = 1 ∧ x⁻¹*y ∈ O := by
    obtain ⟨u,one,_,sm⟩ := pole_inverse hx
    have nx : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
    exact ⟨inv_ne_zero nx,⟨u,eq_inv_of_mul_eq_one_left one,sm⟩,
      inv_mul_cancel₀ nx,by rwa [mul_comm,← div_eq_mul_inv]⟩
  have peak {x y : F} (hx : x ∉ O) (hy : y/x ∉ O) : y ∉ O ∧ x/y ∈ O := by
    have inv := (O.mem_or_inv_mem x).resolve_left hx
    have le := (O.mem_or_inv_mem _).resolve_left hy
    rw [inv_div] at le
    refine ⟨fun m => hy ?_,le⟩
    rw [div_eq_mul_inv]
    exact O.toSubring.mul_mem m inv
  have left (na : a ∉ O) (le : b/a ∈ O) :
      a⁻¹ ≠ 0 ∧ Reduces O a⁻¹ 0 ∧ a⁻¹*a ∈ O ∧ a⁻¹*b ∈ O ∧
        ((a⁻¹ = a⁻¹ ∧ a⁻¹*a = 1) ∨ (a⁻¹ = b⁻¹ ∧ a⁻¹*b = 1)) := by
    obtain ⟨z,s,i,m⟩ := pivot na le
    exact ⟨z,s,by rw [i]; exact O.one_mem,m,.inl ⟨rfl,i⟩⟩
  have right (nb : b ∉ O) (le : a/b ∈ O) :
      b⁻¹ ≠ 0 ∧ Reduces O b⁻¹ 0 ∧ b⁻¹*a ∈ O ∧ b⁻¹*b ∈ O ∧
        ((b⁻¹ = a⁻¹ ∧ b⁻¹*a = 1) ∨ (b⁻¹ = b⁻¹ ∧ b⁻¹*b = 1)) := by
    obtain ⟨z,s,i,m⟩ := pivot nb le
    exact ⟨z,s,m,by rw [i]; exact O.one_mem,.inr ⟨rfl,i⟩⟩
  rcases bad with na|nb
  · by_cases p : b/a ∈ O
    · exact ⟨_,left na p⟩
    exact ⟨_,right (peak na p).1 (peak na p).2⟩
  · by_cases p : a/b ∈ O
    · exact ⟨_,right nb p⟩
    exact ⟨_,left (peak nb p).1 (peak nb p).2⟩

theorem iterate69 (closed : Stable D M) (bd : ∀ z ∈ M, η*D z/z ∈ O)
    {z : F} (mem : z ∈ M) (n : ℕ) : η^n * D^[n] z / z ∈ O := by
  have m (i : ℕ) : D^[i] z ∈ M := by
    induction i with
    | zero => exact mem
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact closed _ ih
  induction n with
  | zero =>
    rw [pow_zero,one_mul,Function.iterate_zero_apply]
    by_cases nz : z = 0
    · rw [nz,div_zero]; exact O.zero_mem
    rw [div_self nz]; exact O.one_mem
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hz : D^[n] z = 0
    · rw [hz,map_zero,mul_zero,zero_div]; exact O.zero_mem
    have q := O.toSubring.mul_mem (bd _ (m n)) ih
    rw [pow_succ]
    convert q using 1
    by_cases nz : z = 0
    · simp [nz]
    field_simp
    ring

end QSR.Integration.Ord.AxisField.Lower
