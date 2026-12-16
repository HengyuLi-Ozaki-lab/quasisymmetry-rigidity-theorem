import ExpBase79

/-! A transcendental constant, a unit-speed coordinate, and a nonzero
exponential are independent over ℂ. We do not assume that ℂ exhausts
the constants or that the derivation extends analytically. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open Polynomial Cardinal
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [Algebra ℂ F] {E : IntermediateField ℂ F}
    {d : Derivation ℂ F F} {w t : F}

private theorem constant_adjoin79 (dw : d w = 0) :
    ∀ x ∈ IntermediateField.adjoin ℂ ({w} : Set F), d x = 0 := by
  intro x hx
  refine IntermediateField.adjoin_induction ℂ (p:=fun y _ => d y = 0)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ (rfl : _ = w)
    exact dw
  · exact fun _ => Derivation.map_algebraMap _ _
  · intro a b _ _ da db
    rw [Derivation.map_add,da,db,add_zero]
  · intro a _ da
    by_cases h : a = 0
    · rw [h,inv_zero,Derivation.map_zero]
    rw [← one_div,deriv_div d _ _ h,Derivation.map_one_eq_zero,da,
      zero_mul,mul_zero,sub_zero,zero_div]
  · intro a b _ _ da db
    rw [Derivation.leibniz,da,db,smul_zero,smul_zero,add_zero]

private theorem clock_eval79 (hd : ∀ x ∈ E, d x = 0)
    (dt : d t = 1) (p : E[X]) :
    d (aeval t p) = aeval t (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero]
    exact hd _ a.2
  | add p q hp hq =>
    rw [map_add,Derivation.map_add,map_add,map_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
      map_mul (aeval t) _ Polynomial.X,map_mul (aeval t) (derivative _) Polynomial.X,
      aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dt,ih]
    ring

private theorem clock_trans79 (hd : ∀ x ∈ E, d x = 0)
    (dt : d t = 1) : Transcendental E t := by
  intro alg
  have ev := minpoly.aeval E t
  have nz := (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero ev
  have eq := clock_eval79 hd dt (minpoly E t)
  rw [ev,Derivation.map_zero] at eq
  exact nz eq.symm

private theorem clock_noexp79 (hd : ∀ x ∈ E, d x = 0) (dt : d t = 1)
    (n : ℕ) (hn : 0 < n) (x : F) (hx : x ∈ IntermediateField.adjoin E {t})
    (nx : x ≠ 0) : d x ≠ (n:F)*x := by
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α := t) x).mp hx
  obtain ⟨hp,hq⟩ := div_ne_zero_iff.mp nx
  rw [deriv_div d _ _ hq,clock_eval79 hd dt,clock_eval79 hd dt]
  exact fraction_slope_ne (clock_trans79 hd dt) p q hp hq n hn

theorem exp_independent79 (D : Derivation ℂ F F) {w t z : F}
    (tw : Transcendental ℂ w) (dw : D w = 0) (dt : D t = 1)
    (dz : D z = z) (nz : z ≠ 0) : AlgebraicIndependent ℂ ![w,t,z] := by
  let E := IntermediateField.adjoin ℂ ({w} : Set F)
  let T := IntermediateField.adjoin ℂ (insert t (E : Set F))
  let H := IntermediateField.adjoin ℂ (Set.range ![w,t,z])
  have mem (i : Fin 3) : ![w,t,z] i ∈ H :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have we : w ∈ E := IntermediateField.mem_adjoin_simple_self ℂ w
  have tt : t ∈ T := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
  have eh : E ≤ H := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem 0))
  have et : E ≤ T := fun _ hx =>
    IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ hx)
  have th : T ≤ H := IntermediateField.adjoin_le_iff.mpr
    (Set.insert_subset_iff.mpr ⟨mem 1,eh⟩)
  have hd : ∀ x ∈ E, D x = 0 := constant_adjoin79 dw
  have sub : T ≤ (IntermediateField.adjoin E {t}).restrictScalars ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr
    apply Set.insert_subset_iff.mpr
    refine ⟨IntermediateField.mem_adjoin_simple_self E t,?_⟩
    intro x hx
    exact (IntermediateField.adjoin E {t}).algebraMap_mem (⟨x,hx⟩ : E)
  have stable : ∀ x ∈ T, D x ∈ T := by
    intro x hx
    apply Fiber.deriv_span (d:=D) (le_refl T) _ hx
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · rw [dt]
      exact one_mem _
    · rw [hd _ hy]
      exact zero_mem _
  have tz : Transcendental T z := exponential_trans79 nz dz stable
    (fun n hn x hx => clock_noexp79 hd dt n hn x (sub hx))
  have base : 1 ≤ Algebra.trdeg ℂ E := by
    apply one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro hz
    exact tw ((isAlgebraic_algHom_iff E.val E.val.injective).mpr
      ((trdeg_eq_zero_iff.mp hz).isAlgebraic (⟨w,we⟩ : E)))
  have st := degree_step et tt (clock_trans79 hd dt)
  have sz := degree_step th (show z ∈ H from mem 2) tz
  have bound := (add_le_add ((add_le_add base le_rfl).trans st) le_rfl).trans sz
  apply independent_at (n:=2)
  norm_num at bound ⊢
  exact bound

end QSR.Integration.Ord.AxisField.Lower
