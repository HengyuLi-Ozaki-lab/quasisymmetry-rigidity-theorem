import Assembly19

/-! Normalize a possible escape of either acceleration in a valuation
subring. The weight-two variable needs no choice of a square root. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing
set_option maxHeartbeats 950000
variable {F : Type*} [Field F] {V : ValuationSubring F} {x y : F}

theorem pole_inverse (out : x ∉ V) :
    ∃ e : V, (e : F) * x = 1 ∧ e ≠ 0 ∧ residue V e = 0 := by
  have nx : x ≠ 0 := by rintro rfl; exact out V.zero_mem
  let e : V := ⟨x⁻¹,(V.mem_or_inv_mem x).resolve_left out⟩
  have one : (e : F) * x = 1 := inv_mul_cancel₀ nx
  refine ⟨e,one,?_,?_⟩
  · intro z
    rw [z] at one
    simp at one
  · apply Classical.byContradiction
    intro u
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit e).mp u)
    have eq : (e : F) * a = 1 := congrArg Subtype.val ha
    have n : (e : F) ≠ 0 := left_ne_zero_of_mul_eq_one one
    exact out ((mul_left_cancel₀ n (eq.trans one.symm)) ▸ a.property)

theorem quadratic_mem {a b : V} (root : x^2 + (a : F)*x + (b : F) = 0) : x ∈ V := by
  by_contra out
  obtain ⟨e,one,_,res⟩ := pole_inverse out
  have eq : 1 + a*e + b*e^2 = (0 : V) := by
    apply Subtype.ext
    change 1 + (a : F)*e + (b : F)*(e : F)^2 = 0
    linear_combination (e : F)^2*root - (1+(e : F)*x+(a : F)*e)*one
  have h := congrArg (residue V) eq
  simp [res] at h

structure Scale (V : ValuationSubring F) (x y : F) where
  e : V
  s : V
  m : V
  ne : e ≠ 0
  small : residue V e = 0
  first : (s : F) = (e : F)*x
  second : (m : F) = (e : F)*y
  chart : s = 1 ∨ m = 1

theorem scale_of_pole (pole : x ∉ V ∨ y ∉ V) : Nonempty (Scale V x y) := by
  by_cases h : x ≠ 0 ∧ x⁻¹*y ∈ V
  · have out : x ∉ V := by
      intro ix
      have iy := V.mul_mem _ _ ix h.2
      rw [← mul_assoc,mul_inv_cancel₀ h.1,one_mul] at iy
      exact pole.elim (· ix) (· iy)
    obtain ⟨e,one,ne,res⟩ := pole_inverse out
    have z : (e : F) = x⁻¹ := eq_inv_of_mul_eq_one_left one
    have a : (e : F)*y ∈ V := by rw [z]; exact h.2
    exact ⟨⟨e,1,⟨_,a⟩,ne,res,one.symm,rfl,.inl rfl⟩⟩
  have hy : y⁻¹*x ∈ V := by
    by_cases z : x = 0
    · rw [z,mul_zero]; exact V.zero_mem
    have inv := (V.mem_or_inv_mem (x⁻¹*y)).resolve_left fun a => h ⟨z,a⟩
    rwa [mul_inv_rev,inv_inv] at inv
  have ny : y ≠ 0 := by
    rintro rfl
    have out := pole.resolve_right fun a => a V.zero_mem
    exact h ⟨fun z => out (z.symm ▸ V.zero_mem),by rw [mul_zero]; exact V.zero_mem⟩
  have out : y ∉ V := by
    intro iy
    have ix := V.mul_mem _ _ iy hy
    rw [← mul_assoc,mul_inv_cancel₀ ny,one_mul] at ix
    exact pole.elim (· ix) (· iy)
  obtain ⟨e,one,ne,res⟩ := pole_inverse out
  have z : (e : F) = y⁻¹ := eq_inv_of_mul_eq_one_left one
  have a : (e : F)*x ∈ V := by rw [z]; exact hy
  exact ⟨⟨e,⟨_,a⟩,1,ne,res,rfl,one.symm,.inr rfl⟩⟩

end QSR.Integration.Ord.AxisField
