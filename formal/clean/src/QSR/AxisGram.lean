import QSR.GermFlux
import QSR.AxisIntrinsic
import QSR.AffineSection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The Euclidean Gram matrices of the two physical axis conormals. -/
noncomputable section
namespace QSR.AxisGram
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.VacuumRank QSR.GermFlux Matrix Set
open scoped ContDiff

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- The two rows are the differential of field strength and the differential
of its first magnetic derivative, in the original Cartesian metric. -/
def axisGram (B : Field) (x : V) : Mat₂ :=
  let h := grad (strength B) x
  let g := grad (alongB B) x
  !![h ⬝ᵥ h, h ⬝ᵥ g; g ⬝ᵥ h, g ⬝ᵥ g]

private theorem gram_symmetric (B : Field) (x : V) : (axisGram B x).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisGram, dotProduct_comm]

private theorem gram_product {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    strength B x * (axisGram B x).det = delta B x ^ 2 := by
  obtain ⟨h,g,_⟩ := axis_observations ho he hq hx hz
  let n := numerator B x
  have eqn : delta B x • B x = strength B x • n :=
    common_normal ((eval_grad _ _ _).trans h) ((eval_grad _ _ _).trans g)
  have e := congrArg (fun w : V => w ⬝ᵥ n) eqn
  simp only [smul_dotProduct, smul_eq_mul] at e
  have gd : (axisGram B x).det = n ⬝ᵥ n := by
    simp only [axisGram, det_fin_two_of, n, numerator, cross_dot_cross]
  rw [gd, pow_two]
  exact e.symm

/-- The signed triple product itself is constant on the entire original
critical set. The square divided by the physical strength is its Gram determinant. -/
theorem axis_gram_invariants {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ H D : ℝ, 0 < H ∧ D ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      strength B x = H ∧ delta B x = D ∧ (axisGram B x).det = D^2/H := by
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  have inside (t : ℝ) := hin (mem_range_self t)
  have hz (t : ℝ) := (crit _ (subset_closure (inside t))).mpr (mem_range_self t)
  obtain ⟨c,H,cn,hH,geom⟩ := strongQS_axis_geometry ho he hq
  have dt (t : ℝ) : HasDerivAt (delta B ∘ γ) 0 t := by
    have cl := subset_closure (inside t)
    have inv := (generator_invariants ho he hq (inside t)).2.2.2
    obtain ⟨r,hr⟩ := flux_axis_tangency ho he hq.flux hγ hin hz hd t
    have rn : r ≠ 0 := fun z => he.nonzero _ cl (by simp [hr,z])
    rw [(geom _ cl (hz t)).1, hr, map_smul, map_smul] at inv
    have zero := (mul_eq_zero.mp ((mul_eq_zero.mp inv).resolve_left cn)).resolve_left rn
    have ds := (data_smooth (smoothAt_of_near he.smoothB cl)).2.2.2.2.differentiableAt (by simp)
    exact (ds.hasFDerivAt.comp_hasDerivAt t (hγ.1.differentiable (by simp) t).hasDerivAt).congr_deriv zero
  have eqn := is_const_of_deriv_eq_zero (fun t => (dt t).differentiableAt) (fun t => (dt t).deriv)
  refine ⟨H, delta B (γ 0), hH, strongQS_axis_rank ho he hq (subset_closure (inside 0)) (hz 0), ?_⟩
  intro x hx hc
  obtain ⟨t,rfl⟩ := (crit _ hx).mp hc
  have hs : strength B (γ t) = H := (geom _ hx hc).2.1
  have hdlt : delta B (γ t) = delta B (γ 0) := eqn t 0
  refine ⟨hs,hdlt,(eq_div_iff hH.ne').mpr ?_⟩
  rw [mul_comm, ← hs, ← hdlt]
  exact gram_product ho he hq (inside t) hc

/-- One strictly positive number is the Gram determinant at every true axis point. -/
theorem axis_gram_det_pos_constant {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → (axisGram B x).det = d := by
  obtain ⟨H,D,hH,hn,eqn⟩ := axis_gram_invariants ho he hq
  exact ⟨_,div_pos (sq_pos_of_ne_zero hn) hH,fun x hx hz => (eqn x hx hz).2.2⟩

private theorem det_line (A D : Mat₂) (t : ℝ) :
    (A+t • D).det = A.det + t*(A.adjugate*D).trace + t^2*D.det := by
  simp [det_fin_two, trace_fin_two, adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_two]
  ring

/-- A line through two distinct symmetric matrices with a common positive
determinant and positive leading entry cannot meet that determinant level a third time. -/
theorem three_not_collinear {A B C : Mat₂} (sa : A.IsSymm) (sb : B.IsSymm)
    (ha : 0 < A 0 0) (hd : 0 < A.det) (db : B.det = A.det) (dc : C.det = A.det)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) :
    ¬ Collinear ℝ ({A,B,C} : Set Mat₂) := by
  intro coll
  have line := coll.mem_affineSpan_of_mem_of_ne (by simp : A ∈ ({A,B,C} : Set Mat₂))
    (by simp : B ∈ ({A,B,C} : Set Mat₂)) (by simp : C ∈ ({A,B,C} : Set Mat₂)) ab
  let D := B-A
  have span : (C-A) +ᵥ A ∈ line[ℝ,A,B] := by simpa using line
  obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair.mp span
  change t • D = C-A at ht
  have e1 : A+D = B := by dsimp [D]; abel
  have et : A+t • D = C := by rw [ht]; abel
  have zt : t ≠ 0 := by rintro rfl; exact ac (by simpa using et)
  have ot : t ≠ 1 := by rintro rfl; exact bc (by simpa [e1] using et)
  have r1 := det_line A D 1
  simp only [one_smul,e1,db,one_mul,one_pow] at r1
  have rt := det_line A D t
  rw [et,dc] at rt
  have factor : t*(t-1)*D.det = 0 := by linear_combination t*r1 - rt
  have dz := (mul_eq_zero.mp factor).resolve_left (mul_ne_zero zt (sub_ne_zero.mpr ot))
  have mixed : (A.adjugate*D).trace = 0 := by linarith
  have tr : (A⁻¹*D).trace = 0 := by
    rw [Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, mixed, smul_zero]
  have unit := QSR.AffineSection.nonsingular_tangent sa (sb.sub sa) ha hd
    (show D ≠ 0 from sub_ne_zero.mpr ab.symm) tr
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D).mp unit)) dz

/-- Three different physical Gram matrices at critical points of the given
flux are affinely independent in the ambient matrix space. -/
theorem axis_gram_three_not_collinear {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x y z : V} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) (hz : z ∈ closure Ω)
    (cx : grad ψ x = 0) (cy : grad ψ y = 0) (cz : grad ψ z = 0)
    (xy : axisGram B x ≠ axisGram B y) (xz : axisGram B x ≠ axisGram B z)
    (yz : axisGram B y ≠ axisGram B z) :
    ¬ Collinear ℝ ({axisGram B x, axisGram B y, axisGram B z} : Set Mat₂) := by
  obtain ⟨d,dp,same⟩ := axis_gram_det_pos_constant ho he hq
  have hn : grad (strength B) x ≠ 0 := by
    intro ez
    exact strongQS_axis_rank ho he hq hx cx (by simp [delta,numerator,ez])
  have h00 : 0 < axisGram B x 0 0 := by
    change 0 < grad (strength B) x ⬝ᵥ grad (strength B) x
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hn))
  exact three_not_collinear (gram_symmetric _ _) (gram_symmetric _ _) h00
    ((same _ hx cx).symm ▸ dp) ((same _ hy cy).trans (same _ hx cx).symm)
    ((same _ hz cz).trans (same _ hx cx).symm) xy xz yz

private theorem gram_entry_continuous {B : Field} {x : V} (hb : ContDiffAt ℝ ∞ B x)
    (i j : Fin 2) : ContinuousAt (fun y => axisGram B y i j) x := by
  obtain ⟨sh,sg,_⟩ := data_smooth hb
  have reg {f : Scalar} (df : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (grad f) x :=
    coordGradient.contDiff.contDiffAt.comp x (df.fderiv_right (m := ∞) (by simp))
  have hd {f g : Scalar} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
      ContinuousAt (fun y => grad f y ⬝ᵥ grad g y) x :=
    ((dotCLM.contDiff.contDiffAt.comp x (reg hf)).clm_apply (reg hg)).continuousAt
  fin_cases i <;> fin_cases j <;>
    first | exact hd sh sh | exact hd sh sg | exact hd sg sh | exact hd sg sg

/-- Two distinct Gram values anywhere on the physical axis already guarantee a
third section whose matrix is outside their affine line. -/
theorem axis_gram_third_section {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {x y : V} (hx : x ∈ closure Ω) (hy : y ∈ closure Ω)
    (cx : grad ψ x = 0) (cy : grad ψ y = 0) (xy : axisGram B x ≠ axisGram B y) :
    ∃ z ∈ Ω, grad ψ z = 0 ∧
      ¬ Collinear ℝ ({axisGram B x, axisGram B y, axisGram B z} : Set Mat₂) := by
  obtain ⟨γ,hγ,hin,crit,_⟩ := hq.flux.axis
  obtain ⟨s,rfl⟩ := (crit _ hx).mp cx
  obtain ⟨t,rfl⟩ := (crit _ hy).mp cy
  obtain ⟨i,j,diff⟩ : ∃ i j, axisGram B (γ s) i j ≠ axisGram B (γ t) i j := by
    by_contra! h
    exact xy (Matrix.ext h)
  let f := fun v => axisGram B (γ v) i j
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun v =>
    (gram_entry_continuous (smoothAt_of_near he.smoothB (subset_closure (hin (mem_range_self v)))) i j).comp
      hγ.1.continuous.continuousAt
  change f s ≠ f t at diff
  obtain ⟨r,hr⟩ : (f s+f t)/2 ∈ range f := by
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact intermediate_value_univ s t cf ⟨by linarith,by linarith⟩
    · exact intermediate_value_univ t s cf ⟨by linarith,by linarith⟩
  have hrin := hin (mem_range_self r)
  have hrz := (crit _ (subset_closure hrin)).mpr (mem_range_self r)
  refine ⟨γ r,hrin,hrz,axis_gram_three_not_collinear ho he hq hx hy (subset_closure hrin)
    cx cy hrz xy ?_ ?_⟩
  all_goals
    intro e
    apply diff
    have ep := congrFun (congrFun e i) j
    first | change f s = f r at ep | change f t = f r at ep
    linarith

#print axioms axis_gram_invariants
#print axioms axis_gram_det_pos_constant
#print axioms three_not_collinear
#print axioms axis_gram_three_not_collinear
#print axioms axis_gram_third_section
end QSR.AxisGram
