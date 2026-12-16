import Symbols33

/-! The first three derivatives of the radial invariant in the symbol calculus. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j) {X Z : ℕ → F}
    (hx : ∀ n, f.Sym n (d^[n+1] f.x) (X (n+1)))
    (hy : ∀ n, f.Sym n (d^[n+1] f.y) (Z (n+1)))
include hx hy

theorem radial_first : f.Sym 0 f.s (2*(f.x*X 1+f.y*Z 1)) := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have eq : f.s = 2*(f.x*d f.x+f.y*d f.y) := by
    simp only [s,N,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul]
    ring
  rw [eq]
  exact Sym.left two ((Sym.left f.xy_mem.1 (hx 0)).add (Sym.left f.xy_mem.2 (hy 0)))

variable [CharZero F]

theorem radial_second (ds : f.W 1 (d f.s)) :
    f.W 1 (f.x*X 2+f.y*Z 2+((X 1)^2+(Z 1)^2)) := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have eq : d f.s = 2*(f.x*d (d f.x)+f.y*d (d f.y)+(d f.x*d f.x+d f.y*d f.y)) := by
    simp only [s,N,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul]
    ring
  rw [eq] at ds
  have rep := ((Sym.left f.xy_mem.1 (hx 1)).add (Sym.left f.xy_mem.2 (hy 1))).add
    (((hx 0).mul (hx 0)).add ((hy 0).mul (hy 0)))
  rw [pow_two,pow_two]
  exact (f.shift_lower rep.error).mp ((f.scale_lower two two_ne_zero).mp ds)

theorem radial_third (ds : f.W 1 (d f.s)) (dl : f.W 3 (d f.ell)) :
    f.W 2 (f.x*X 3+f.y*Z 3+3*(X 1*X 2+Z 1*Z 2)) := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have three : (3:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 3
  have eq : d (d f.s) = 2*(f.x*d (d (d f.x))+f.y*d (d (d f.y))+
      3*(d f.x*d (d f.x)+d f.y*d (d f.y))) := by
    simp only [s,N,pow_two,Derivation.map_add,Derivation.leibniz,smul_eq_mul]
    ring
  have dds := ds.rate ds dl
  rw [eq] at dds
  have rep := ((Sym.left f.xy_mem.1 (hx 2)).add (Sym.left f.xy_mem.2 (hy 2))).add
    (Sym.left three (((hx 0).mul (hx 1)).add ((hy 0).mul (hy 1))))
  exact (f.shift_lower rep.error).mp ((f.scale_lower two two_ne_zero).mp dds)

end QSR.Integration.Ord.AxisField.Fiber
