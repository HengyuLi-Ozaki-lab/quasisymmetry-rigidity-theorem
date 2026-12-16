import Assembly39

/-! A differentiated polar balance. After removing the factors s and
ell, the two coefficients have weights at most three and two. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j)

noncomputable def balance := f.N^2*f.ell*(f.N^2*f.ell+f.s^2)

theorem balance_rate :
    d f.balance = f.N^2*(2*f.N^2*f.ell+f.s^2)*(d f.ell+2*f.s*f.ell/f.N) +
      2*f.N^2*f.s*f.ell*d f.s := by
  simp only [balance,pow_two,Derivation.map_add,Derivation.leibniz,
    smul_eq_mul,show d f.N = f.s from rfl]
  field_simp [f.N_ne]
  ring

theorem balance_decomp (ds : f.W 1 (d f.s))
    (r : f.W 2 (d f.ell+2*f.s*f.ell/f.N)) :
    ∃ v t : F, f.W 3 v ∧ f.W 2 t ∧ d f.balance = f.s*v+f.ell*t := by
  have two : (2:F) ∈ layer d k j 1 := by simpa using (layer d k j 1).natCast_mem 2
  have n := f.Nz_mem.1
  have v := (W.left (pow_mem n 2) (W.rad.mul r)).add
    (W.left (mul_mem two (pow_mem n 2)) (W.jerk.mul ds))
  have t := W.left (mul_mem two (pow_mem n 4)) r
  refine ⟨_,_,v,t,?_⟩
  rw [f.balance_rate]
  ring

end QSR.Integration.Ord.AxisField.Fiber
