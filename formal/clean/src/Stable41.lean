import Base41
import CutOps41

/-! Differentiation of E₂ along the distinguished angular direction. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

def Still (x : F) : Prop := x ∈ layer d k j 1 ∧ f.Cut 0 (d x)

theorem stable {x : F} (b : x ∈ layer d k j 0) : f.Still x :=
  ⟨layers_mono d k j (show 0 ≤ 1 by decide) b, .low (.base (deriv_layer d k j b))⟩

theorem fixed_N : f.Still f.N := by
  refine ⟨f.Nz_mem.1,?_⟩
  simpa only [mul_one] using
    (Cut.slope (f:=f) (W.base (one_mem (layer d k j 1))))

namespace Still
variable {f} {x y : F}
theorem add (a : f.Still x) (b : f.Still y) : f.Still (x+y) := by
  exact ⟨add_mem a.1 b.1,by rw [Derivation.map_add]; exact a.2.add b.2⟩
theorem neg (a : f.Still x) : f.Still (-x) := by
  exact ⟨neg_mem a.1,by rw [map_neg]; exact a.2.neg⟩
theorem sub (a : f.Still x) (b : f.Still y) : f.Still (x-y) := by
  exact ⟨sub_mem a.1 b.1,by rw [map_sub]; exact a.2.sub b.2⟩
theorem mul (a : f.Still x) (b : f.Still y) : f.Still (x*y) := by
  refine ⟨mul_mem a.1 b.1,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact (Cut.left a.1 b.2).add (Cut.left b.1 a.2)
end Still

theorem linear_rate {A B C : F} (a : f.Still A) (b : f.Still B) (c : f.Still C) :
    f.Cut 0 (d (A*f.z+B*(f.N/f.z)+C) - (A*f.z-B*(f.N/f.z))*f.m) := by
  have w := div_mem f.Nz_mem.1 f.Nz_mem.2
  have e : f.Cut 0 (d (f.N/f.z)+(f.N/f.z)*f.m) := by
    have z : d (f.N/f.z) + (f.N/f.z)*f.m = d f.N/f.z := by
      rw [deriv_div d _ _ f.z_ne,f.dz]
      field_simp (config := {maxDischargeDepth := 35}) [f.z_ne]
      ring
    rw [z]
    exact f.fixed_N.2.div f.Nz_mem.2
  convert (((a.2.right f.Nz_mem.2).add (b.2.right w)).add c.2).add
    (Cut.left b.1 e) using 1
  rw [Derivation.map_add,Derivation.map_add,Derivation.leibniz,Derivation.leibniz,
    f.dz]
  simp only [smul_eq_mul]
  ring

theorem e2_terms {u v a : F} (hu : u ∈ layer d k j 0) (hv : v ∈ layer d k j 0)
    (ha : a ∈ layer d k j 0) :
    f.E2 u v a ∈ layer d k j 1 ∧ f.Cut 0 (d (f.E2 u v a)-f.dE2 u v*f.m) := by
  have num (n : ℕ) : (n:F) ∈ layer d k j 0 := (layer d k j 0).natCast_mem n
  have two : (2:F) ∈ layer d k j 0 := by simpa using num 2
  have three : f.Still 3 := f.stable (by simpa using num 3)
  have four : (4:F) ∈ layer d k j 0 := by simpa using num 4
  have five : (5:F) ∈ layer d k j 0 := by simpa using num 5
  have j0 : j ∈ layer d k j 0 := (pair_mem d k j (le_refl 0)).2
  have A := ((three.mul f.fixed_N).mul (f.stable hu)).sub (f.stable (div_mem hv two))
  have B := (f.fixed_N.neg.mul (f.stable hu)).add (f.stable (div_mem hv two))
  have C := f.fixed_N.mul (f.stable (add_mem
    (div_mem (mul_mem (mul_mem five ha) j0) two) (mul_mem (mul_mem four (ii_mem _)) hu)))
  exact ⟨add_mem (add_mem (mul_mem A.1 f.Nz_mem.2)
    (mul_mem B.1 (div_mem f.Nz_mem.1 f.Nz_mem.2))) C.1,f.linear_rate A B C⟩

end QSR.Integration.Ord.AxisField.Fiber
