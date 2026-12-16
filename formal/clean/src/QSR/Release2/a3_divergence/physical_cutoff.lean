import QSR.Release2.a3_divergence.physical_dilation
import QSR.Release2.front_coordinates.label_cutoff
import QSR.Release2.front_residuals.error_majorant

/-! Actual radial cutoff for a coupled fourth-order system. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Filter Metric
open scoped Topology
open private germ_D germ_lap lap_cn from QSR.Release2.front_coordinates.label_cutoff

/-- Every density uses only the germs of the three physical components. -/
theorem congr_point_system (A : MatrixField) {f g : VectorField} {x : V}
    (h : ∀ i,(f i).value=ᶠ[𝓝 x](g i).value) :
    pointProduct3 A f x=pointProduct3 A g x ∧ pointMass3 f x=pointMass3 g x := by
  have d1 (i j : Fin 3) : D j (f i) x=D j (g i) x := (germ_D (h i) j).self_of_nhds
  have d2 (i j l : Fin 3) : D j (D l (f i)) x=D j (D l (g i)) x :=
    (germ_D (germ_D (h i) l) j).self_of_nhds
  have d3 (i j l m : Fin 3) : D j (D l (D m (f i))) x=D j (D l (D m (g i))) x :=
    (germ_D (germ_D (germ_D (h i) m) l) j).self_of_nhds
  have hl (i : Fin 3) : (lap (f i)).value=ᶠ[𝓝 x](lap (g i)).value :=
    (h i).eventuallyEq_nhds.mono (fun _ hu => germ_lap hu)
  have fourth (i j l : Fin 3) : D j (D l (lap (f i))) x=D j (D l (lap (g i))) x :=
    (germ_D (germ_D (hl i) l) j).self_of_nhds
  exact ⟨by simp only [pointProduct3,hessianOperator,total_val,mul_val,fourth],
    by simp only [pointMass3,third_tensor,hessSq,gradSq,gradProd,total_val,square,mul_val,
        fun i => (h i).self_of_nhds,d1,d2,d3]⟩

private theorem point_product_zero (A : MatrixField) (x : V) : pointProduct3 A (fun _ => cn 0) x=0 := by
  have dl (i : Fin 3) : D i (cn 0)=cn 0 := (Smooth.mk.injEq ..).mpr (funext (D_cn i 0))
  have la : lap (cn 0)=cn 0 := (Smooth.mk.injEq ..).mpr (funext (lap_cn 0))
  simp only [pointProduct3,la,hessianOperator,total_val,mul_val,dl,cn_val,mul_zero,Finset.sum_const_zero,zero_pow (by decide : 2≠0)]

private theorem point_mass_nonneg (f : VectorField) (x : V) : 0≤pointMass3 f x := by
  simp only [pointMass3,gradSq,gradProd,hessSq,third_tensor,total_val,square,mul_val]
  exact Finset.sum_nonneg fun _ _ =>
    add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The system holds up to one compact scalar error below the high-weight
transition. On the closed outer sphere the stated core-or-zero alternative is used. -/
theorem physical_cutoff (A : MatrixField) (U : VectorField) (φ : Smooth) (O : Set V)
    {a b₀ b₁ k : ℝ} (ap : 0<a) (gap : b₀<b₁) (kn : 0≤k)
    (cover : closedBall (0:V) (2*a)⊆O)
    (pde : ∀ x∈O,pointProduct3 A U x≤k*pointMass3 U x)
    (high : ∀ x∈closedBall (0:V) (2*a),b₀<φ x →
      x∈ball (0:V) a ∨ ∀ i,(U i).value=ᶠ[𝓝 x] 0) :
    ∃ (f : VectorField) (e : Smooth),(∀ i,CS (f i)) ∧
      (∀ i,tsupport (f i).value⊆closedBall (0:V) (2*a)) ∧
      (∀ i,(f i).value=ᶠ[𝓝 (0:V)](U i).value) ∧ CS e ∧ (∀ x,b₁≤φ x → e x=0) ∧
      ∀ x,pointProduct3 A f x≤k*pointMass3 f x+(e x)^2 := by
  let bump : ContDiffBump (0:V) := ⟨a,2*a,ap,by linarith⟩
  let χ : Smooth := ⟨bump,bump.contDiff⟩
  let f : VectorField := fun i => χ*U i
  let K := closedBall (0:V) (2*a)
  let R (x : V) := pointProduct3 A f x-k*pointMass3 f x
  have compact : IsCompact K := isCompact_closedBall .. 
  have fc (i : Fin 3) : CS (f i) := CS_mul_right (show CS χ from bump.hasCompactSupport)
  have supp (i : Fin 3) : tsupport (f i).value⊆K := by
    change tsupport (χ.value*(U i).value)⊆_
    exact tsupport_mul_subset_left.trans (by rw [show tsupport χ.value=K from bump.tsupport_eq])
  have core {x : V} (hx : x∈ball (0:V) a) (i : Fin 3) : (f i).value=ᶠ[𝓝 x](U i).value := by
    have one : χ.value=ᶠ[𝓝 x] 1 := bump.eventuallyEq_one_of_mem_ball hx
    filter_upwards [one] with z hz
    change χ z*U i z=U i z
    rw [show χ z=1 from hz,one_mul]
  have off {x : V} (hx : x∉K) : pointProduct3 A f x=0 := by
    have germ (i : Fin 3) : (f i).value=ᶠ[𝓝 x](cn 0).value :=
      not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (supp i h))
    exact (congr_point_system A (g:=fun _ => cn 0) germ).1.trans (point_product_zero A x)
  have posloc {x : V} (positive : 0<R x) : x∈K := by
    by_contra out
    have n := mul_nonneg kn (point_mass_nonneg f x)
    dsimp only [R] at positive
    rw [off out] at positive
    linarith
  have nonpositive {x : V} (hx : x∈K) (weight : b₀<φ x) : R x≤0 := by
    have germ (i : Fin 3) : (f i).value=ᶠ[𝓝 x](U i).value := by
      obtain inside | vanish := high x hx weight
      · exact core inside i
      · filter_upwards [vanish i] with z hz
        change χ z*U i z=U i z
        rw [show U i z=0 from hz,mul_zero]
    obtain ⟨principal,lower⟩ := congr_point_system A germ
    exact sub_nonpos.mpr (principal ▸ lower ▸ pde x (cover hx))
  have cont : Continuous (pointProduct3 A f) := continuous_finset_sum Finset.univ fun i _ =>
    (hessianOperator A (lap (f i))).regular.continuous.pow 2
  obtain ⟨B,cap⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨e,ec,below,dom⟩ := QSR.FrontResidual.common_low_error φ compact gap |B|
  have bound (x : V) : R x≤|B| := by
    by_cases h : 0<R x
    · have p := cap x (posloc h)
      have ub : pointProduct3 A f x≤B := (le_abs_self _).trans p
      exact ((sub_le_self _ (mul_nonneg kn (point_mass_nonneg f x))).trans ub).trans (le_abs_self B)
    · exact (le_of_not_gt h).trans (abs_nonneg _)
  have result := dom R bound (fun x hx => ⟨posloc hx,le_of_not_gt (fun hg => (not_lt_of_ge (nonpositive (posloc hx) hg)) hx)⟩)
  exact ⟨f,e,fc,supp,core (mem_ball_self ap),ec,below,fun x => by
    have hx := result x
    dsimp only [R] at hx
    linarith⟩

#print axioms congr_point_system
#print axioms physical_cutoff
end QSR.Divergence
