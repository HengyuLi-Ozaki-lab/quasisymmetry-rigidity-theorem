import QSR.Release2.front_coordinates.invariant_periodic
noncomputable section
namespace QSR.FrontCoordinates.ActualChart
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontInvariant Set Metric Function Filter
open scoped Topology ContDiff

theorem three_column_bound (L : Cyl→L[ℝ] ℝ) :
    ‖L‖≤|L (1,0,0)|+|L (0,1,0)|+|L (0,0,1)| := by
  apply L.opNorm_le_bound (by positivity)
  rintro ⟨t,r,l⟩
  have split : ((t,r,l):Cyl)=t • ((1,0,0):Cyl)+r • ((0,1,0):Cyl)+l • ((0,0,1):Cyl) := by simp
  have tt : |t|≤‖((t,r,l):Cyl)‖ := by simp only [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left ..
  have rr : |r|≤‖((t,r,l):Cyl)‖ := by simp only [Prod.norm_def,Real.norm_eq_abs]; exact (le_max_left ..).trans (le_max_right ..)
  have ll : |l|≤‖((t,r,l):Cyl)‖ := by simp only [Prod.norm_def,Real.norm_eq_abs]; exact (le_max_right ..).trans (le_max_right ..)
  have left := congrArg L split
  simp only [map_add,map_smul,smul_eq_mul] at left
  rw [Real.norm_eq_abs,left]
  calc
    _≤(|t| * |L (1,0,0)|+|r| * |L (0,1,0)|)+|l| * |L (0,0,1)| := by
      apply (abs_add_le ..).trans
      simp only [abs_mul]; linarith only [abs_add_le (t*L (1,0,0)) (r*L (0,1,0)),abs_mul t (L (1,0,0)),abs_mul r (L (0,1,0))]
    _≤_ := by nlinarith only [mul_le_mul_of_nonneg_right tt (abs_nonneg (L (1,0,0))),
      mul_le_mul_of_nonneg_right rr (abs_nonneg (L (0,1,0))),mul_le_mul_of_nonneg_right ll (abs_nonneg (L (0,0,1)))]

theorem local_gradient_comparison {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {b : ℝ} (br : b<r) :
    ∃ C≥1, ∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b,∀ f : V→ℝ,
      let E := periodicPosition F H
      DifferentiableAt ℝ f (E q) → let L := fderiv ℝ (f ∘ E) q
        ‖fderiv ℝ f (E q)‖≤C*(|L (1,0,0)|+|L (0,1,0)|+|L (0,0,1)|) := by
  let E := periodicPosition F H
  let K := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b
  have sm (q : Cyl) (hq : q∈K) := (ch.periodic_fields dom eq qs (closedBall_subset_ball br hq.2)).2.1
  have inv (q : Cyl) (hq : q∈K) := (actual_rotation_components (a:=0) (o:=0) dom eq qs ch (closedBall_subset_ball br hq.2)).1
  have cont : ContinuousOn (fun q => (fderiv ℝ E q).inverse) K := fun q hq =>
    ((inv q hq).contDiffAt_map_inverse.comp q ((sm q hq).fderiv_right (m:=∞) (by simp))).continuousAt.continuousWithinAt
  obtain ⟨M,bound⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:ℝ×ℝ) b)).exists_bound_of_continuousOn cont
  refine ⟨max 1 M,le_max_left ..,?_⟩
  intro q hq f _ df L
  have h : L.comp (fderiv ℝ E q).inverse=fderiv ℝ f (E q) := by
    ext v
    change fderiv ℝ (f ∘ E) q ((fderiv ℝ E q).inverse v)=_
    rw [fderiv_comp q df ((sm q hq).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      show fderiv ℝ E q ((fderiv ℝ E q).inverse v)=v from ((inv q hq).inverse_apply_eq.mp rfl).symm]
  rw [←h]
  exact (L.opNorm_comp_le _).trans ((mul_le_mul (three_column_bound L) ((bound q hq).trans (le_max_right 1 M))
    (norm_nonneg _) (by positivity)).trans_eq (mul_comm ..))

theorem local_first_jet {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {b : ℝ} (br : b<r) :
    ∃ C≥1, ∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b,∀ f : V→ℝ,
      let E := periodicPosition F H
      DifferentiableAt ℝ f (E q) →
        ‖fderiv ℝ (f ∘ E) q‖≤C*‖fderiv ℝ f (E q)‖ ∧
        ‖fderiv ℝ f (E q)‖≤C*‖fderiv ℝ (f ∘ E) q‖ := by
  let E := periodicPosition F H
  let K := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b
  have sm (q : Cyl) (hq : q∈K) := (ch.periodic_fields dom eq qs (closedBall_subset_ball br hq.2)).2.1
  have inv (q : Cyl) (hq : q∈K) := (actual_rotation_components (a:=0) (o:=0) dom eq qs ch (closedBall_subset_ball br hq.2)).1
  have d (q : Cyl) (hq : q∈K) := (sm q hq).fderiv_right (m:=∞) (by simp)
  have cd : ContinuousOn (fderiv ℝ E) K := fun q hq => (d q hq).continuousAt.continuousWithinAt
  have ci : ContinuousOn (fun q => (fderiv ℝ E q).inverse) K := fun q hq =>
    ((inv q hq).contDiffAt_map_inverse.comp q (d q hq)).continuousAt.continuousWithinAt
  have ck : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M,m⟩ := ck.exists_bound_of_continuousOn cd
  obtain ⟨N,n⟩ := ck.exists_bound_of_continuousOn ci
  let C := max (max 1 M) N
  refine ⟨C,(le_max_left 1 M).trans (le_max_left ..),?_⟩
  intro q hq f _ df
  let L := fderiv ℝ (f ∘ E) q
  have deriv : fderiv ℝ (f ∘ E) q=(fderiv ℝ f (E q)).comp (fderiv ℝ E q) := fderiv_comp q df ((sm q hq).differentiableAt (by simp))
  have h : L.comp (fderiv ℝ E q).inverse=fderiv ℝ f (E q) := by
    ext v
    simp only [L,deriv,ContinuousLinearMap.comp_apply]
    rw [show fderiv ℝ E q ((fderiv ℝ E q).inverse v)=v from ((inv q hq).inverse_apply_eq.mp rfl).symm]
  change ‖L‖≤C*_ ∧ _≤C*‖L‖
  constructor
  · change ‖fderiv ℝ (f ∘ E) q‖≤_
    rw [deriv]
    exact ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left
      ((m q hq).trans ((le_max_right 1 M).trans (le_max_left ..))) (norm_nonneg _))).trans_eq (mul_comm ..)
  · rw [←h]
    exact ((L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((n q hq).trans (le_max_right (max 1 M) N))
      (norm_nonneg _))).trans_eq (mul_comm ..)

#print axioms local_first_jet
#print axioms local_gradient_comparison
end QSR.FrontCoordinates.ActualChart
