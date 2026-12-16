import Terms68

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 13000000
set_option maxRecDepth 9000

/-- A second place, used only in the field of the first residues. -/
theorem elim_center68 {F : Type} [Field F] [Algebra ℂ F] (c : ℂ)
    {w u : F} (ind : AlgebraicIndependent ℂ ![w,u]) :
    w ≠ 0 ∧ ∃ O : ValuationSubring F, ConstantsIn O ∧
      Reduces O (algebraMap ℂ F c * (w⁻¹)^2) 0 ∧ Reduces O (u*(w⁻¹)^2) (-7/40) := by
  have nw : w ≠ 0 := by
    intro eq
    have tw : Transcendental ℂ w := ind.transcendental 0
    rw [eq] at tw
    exact tw isAlgebraic_zero
  let v : Fin 2 → F := ![w⁻¹,u*(w⁻¹)^2]
  have free : AlgebraicIndependent ℂ v := by
    apply Fiber.replace_pair ind
    let L := IntermediateField.adjoin ℂ (Set.range v)
    have t : w⁻¹ ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨0,rfl⟩
    have wt : w ∈ L := by simpa only [inv_inv] using L.inv_mem t
    have scaled : u*(w⁻¹)^2 ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨1,rfl⟩
    intro i
    fin_cases i
    · exact wt
    · have h : u*(w⁻¹)^2*w^2 ∈ L := L.mul_mem scaled (pow_mem wt 2)
      have eq : u*(w⁻¹)^2*w^2 = u := by field_simp
      rw [eq] at h
      exact h
  obtain ⟨O,lo,at0⟩ := place_center free ![0,-7/40]
  change ConstantsIn O at lo
  letI : CharZero (ResidueField O) := lo.characteristic
  have t : Reduces O (w⁻¹) (putConstant lo 0) := lo.shift (at0 0)
  have b : Reduces O (u*(w⁻¹)^2) (putConstant lo (-7/40)) := lo.shift (at0 1)
  rw [map_zero] at t
  rw [map_div₀,map_neg,map_ofNat,map_ofNat] at b
  refine ⟨nw,O,lo,?_,b⟩
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (lo.specialize c).mul (t.pow 2)

/-- Both systems in the normalized field have the same leading two columns.
Their determinant at the chosen place is nonzero. -/
theorem elim_pair68 {F : Type} [Field F] {O : ValuationSubring F}
    [CharZero (ResidueField O)] {u y r t x z : F} {r₀ t₀ : ResidueField O}
    (lo : ∀ n : ℕ, Reduces O n n) (hu : Reduces O u (-7/40)) (hy : Reduces O y (1/4))
    (hr : Reduces O r r₀) (ht : Reduces O t t₀)
    (a : (8*y-2)*x - 4*z + r = 0) (b : -20*u*x - 13*z + t = 0) :
    Reduces O x ((13*r₀-4*t₀)/14) ∧ Reduces O z (r₀/4) := by
  have h (n : ℕ) : Reduces O (n:F) (n:ResidueField O) := lo n
  have r8 : Reduces O 8 8 := h 8
  have r2 : Reduces O 2 2 := h 2
  have r4 : Reduces O 4 4 := h 4
  have r13 : Reduces O 13 13 := h 13
  have r80 : Reduces O 80 80 := h 80
  have rd := ((r13.mul ((r8.mul hy).sub r2)).add (r80.mul hu)).neg
  have det : Reduces O (-(13*(8*y-2)+80*u)) 14 := by
    convert rd using 1
    norm_num
  have d := det.nonzero (by norm_num)
  have xval := ((r13.mul hr).sub (r4.mul ht)).div det (by norm_num)
  have eq : (13*r-4*t)/(-(13*(8*y-2)+80*u)) = x := by
    apply (div_eq_iff d).mpr
    linear_combination 13*a - 4*b
  rw [eq] at xval
  have zval := ((((r8.mul hy).sub r2).mul xval).add hr).div r4 (by norm_num)
  have eqz : ((8*y-2)*x+r)/4 = z := by
    have n4 : (4:F) ≠ 0 := r4.nonzero (by norm_num)
    apply (div_eq_iff n4).mpr
    linear_combination a
  rw [eqz] at zval
  refine ⟨xval,?_⟩
  convert zval using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
