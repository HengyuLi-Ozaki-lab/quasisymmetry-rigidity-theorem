import LowerTower49
import LowerChart49

/-! The actual low-dimensional field has the same rank as its first
layer. It is finite over any independent tuple of that size in the layer. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem real_rank (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (small : Algebra.trdeg ℂ (intrinsic h) ≤ 3) :
    Algebra.trdeg ℂ (L h 1) = Algebra.trdeg ℂ (intrinsic h) := by
  have t := dependent_closed h r f rows mf ((dependent_iff_three h r f rows mf).mpr small)
  exact t.2.2.2.2.1.symm

theorem actual_finite (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (small : Algebra.trdeg ℂ (intrinsic h) ≤ 3)
    {n : ℕ} (rank : Algebra.trdeg ℂ (intrinsic h) = ↑n)
    {v : Fin n → K} (hi : AlgebraicIndependent ℂ v) (mem : ∀ i, v i ∈ L h 1) :
    FiniteOver (intrinsic h) (IntermediateField.adjoin ℂ (Set.range v)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,gen,_⟩ := dependent_closed h r f rows mf ((dependent_iff_three h r f rows mf).mpr small)
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have eq : intrinsic h = IntermediateField.adjoin ℂ (Set.range f.second_tuple) :=
    gen.trans f.second_tuple_layer
  refine finite_base eq (IntermediateField.adjoin_le_iff.mpr ?_)
    (rank.trans (degree_equal hi).symm) small
  rintro _ ⟨i,rfl⟩
  exact lo (mem i)

theorem scaled_configuration (ind : AlgebraicIndependent ℂ ![k h,j h]) :
    AlgebraicIndependent ℂ ![k h,W h] := by
  let E := IntermediateField.adjoin ℂ (Set.range ![k h,W h])
  have me (i : Fin 2) : ![k h,W h] i ∈ E :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  apply Fiber.replace_pair ind
  intro i
  fin_cases i
  · exact me 0
  · exact (shear_first h (show k h ∈ E from me 0) (me 1)).1

theorem three_configuration (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : AlgebraicIndependent ℂ ![k h,W h] := by
  have big := (real_rank h r f rows mf rank.le).trans rank
  exact scaled_configuration h (configuration big.ge)

def CurvatureThree : Prop :=
  AlgebraicIndependent ℂ ![k h,W h,U h] ∧ FreePole (k h) ![W h,U h] ∧
    FiniteOver (intrinsic h) (IntermediateField.adjoin ℂ (Set.range ![k h,W h,U h]))

def VelocityThree : Prop :=
  let E := IntermediateField.adjoin ℂ (Set.range ![k h,W h,U h])
  IsAlgebraic (IntermediateField.adjoin ℂ (Set.range ![k h,W h])) (U h) ∧
  Transcendental E (X h) ∧ AlgebraicIndependent ℂ ![k h,W h,X h] ∧
  (∃ O : ValuationSubring K, (∀ v ∈ E, v ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0) ∧
  FiniteOver (intrinsic h) (IntermediateField.adjoin ℂ (Set.range ![k h,W h,X h]))

theorem three_places (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) :
    AlgebraicIndependent ℂ ![k h,W h] ∧ (CurvatureThree h ∨ VelocityThree h) := by
  have cfg := three_configuration h r f rows mf rank
  obtain ⟨hk,hw,hu,hx⟩ := first_coords h
  have n : Algebra.trdeg ℂ (intrinsic h) = ↑(3:ℕ) := by simpa only [Nat.cast_ofNat] using rank
  refine ⟨cfg,?_⟩
  by_cases active : AlgebraicIndependent ℂ ![k h,W h,U h]
  · refine .inl ⟨active,pole_from_tuple (v:=![W h,U h]) active,
      actual_finite h r f rows mf rank.le n active ?_⟩
    intro i
    fin_cases i
    · exact hk
    · exact hw
    · exact hu
  right
  let E := IntermediateField.adjoin ℂ (Set.range ![k h,W h,U h])
  have a (i : Fin 3) : ![k h,W h,U h] i ∈ E :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have le : E ≤ L h 1 := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hk
    · exact hw
    · exact hu
  have tx : Transcendental E (X h) := by
    intro alg
    have eq := adjoin_step le hx
      (fun _ sub mx => recover_first h (sub (a 0)) (sub (a 1)) (sub (a 2)) mx) alg
    have bound := eq.le.trans (degree_drop (n:=2) active)
    rw [real_rank h r f rows mf rank.le,rank] at bound
    norm_num at bound
  let E₀ := IntermediateField.adjoin ℂ (Set.range ![k h,W h])
  have sub : E₀ ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact a 0
    · exact a 1
  letI : Algebra E₀ E := (IntermediateField.inclusion sub).toAlgebra
  haveI : IsScalarTower E₀ E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have third := add_third cfg (tx.of_tower_top E₀)
  obtain ⟨O,base,out⟩ := place_of_transcendental E tx
  obtain ⟨e,one,_,zero⟩ := pole_inverse out
  refine ⟨drop_third cfg active,tx,third,
    ⟨O,base,out,e,eq_inv_of_mul_eq_one_left one,zero⟩,actual_finite h r f rows mf rank.le n third ?_⟩
  intro i
  fin_cases i
  · exact hk
  · exact hw
  · exact hx

theorem two_curvature (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 2)
    (cfg : AlgebraicIndependent ℂ ![k h,W h]) :
    FreePole (k h) ![W h] ∧
      FiniteOver (intrinsic h) (IntermediateField.adjoin ℂ (Set.range ![k h,W h])) := by
  have small : Algebra.trdeg ℂ (intrinsic h) ≤ 3 := rank.le.trans (by norm_num)
  have n : Algebra.trdeg ℂ (intrinsic h) = ↑(2:ℕ) := by simpa only [Nat.cast_ofNat] using rank
  refine ⟨pole_from_tuple (v:=![W h]) cfg,actual_finite h r f rows mf small n cfg ?_⟩
  intro i
  fin_cases i
  · exact (first_coords h).1
  · exact (first_coords h).2.1

end QSR.Integration.Ord.AxisField.Lower
