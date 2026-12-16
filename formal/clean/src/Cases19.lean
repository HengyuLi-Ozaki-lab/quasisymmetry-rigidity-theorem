import Fiber19

/-! Exactly what would suffice for the dimension bound in S15. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Cardinal
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1200000

theorem degree_equal {n : ℕ} {F : Type} [Field F] [Algebra ℂ F] {v : Fin n → F}
    (ind : AlgebraicIndependent ℂ v) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range v)) = ↑n := by
  let E := IntermediateField.adjoin ℂ (Set.range v)
  let w : Fin n → E := fun i =>
    ⟨v i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have eq : E.val ∘ w = v := funext fun _ => rfl
  have hi : AlgebraicIndependent ℂ (E.val ∘ w) := eq.symm ▸ ind
  have lo := (hi.of_comp E.val).cardinalMk_le_trdeg
  have up := (adjoin_bound (Set.range v)).trans (mk_range_le (f:=v))
  rw [mk_fin] at lo up
  exact le_antisymm up lo

theorem small_cases {c : Cardinal.{0}} (lo : 1 ≤ c) (up : c ≤ 3) :
    c = 1 ∨ c = 2 ∨ c = 3 := by
  have a : Order.succ (1 : Cardinal) = 2 := by have t := succ_natCast.{0} 1; norm_num at t; exact t
  have b : Order.succ (2 : Cardinal) = 3 := by have t := succ_natCast.{0} 2; norm_num at t; exact t
  rcases lo.eq_or_lt with eq|lt
  · exact .inl eq.symm
  have l := Order.succ_le_of_lt lt
  rw [a] at l
  rcases l.eq_or_lt with eq|lt
  · exact .inr (.inl eq.symm)
  have l := Order.succ_le_of_lt lt
  rw [b] at l
  exact .inr (.inr (le_antisymm up l))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}


def MeasuredFiber (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h))) : Prop :=
  (∃ p q : R, f.p = inc p ∧ f.q = inc q ∧
    (∀ s, p.val s = (Pivot.P m s : ℂ)) ∧ (∀ s, q.val s = (Pivot.Q m s : ℂ))) ∧
  f.N ≠ 0 ∧ f.z ≠ 0 ∧ inc (curvature h)^3 * inc (deltaSection h) = algebraMap ℂ K m.a * f.N ∧
  L h 1 = IntermediateField.adjoin ℂ f.first ∧
  L h 2 = IntermediateField.adjoin ℂ f.second ∧ δ f.s ∈ L h 2 ∧
  L h 3 = IntermediateField.adjoin ℂ f.third ∧ intrinsic h = IntermediateField.adjoin ℂ f.third

def BaseIndependent (h : Ready u m) :=
  AlgebraicIndependent ℂ (first_tuple δ (inc (curvature h)) (inc (shear h)))

def Alternatives (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h))) : Prop :=
  (Transcendental (L h 1) f.s ∨ Transcendental (L h 1) f.m) ∨
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3)))

theorem alternatives (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h)))
    {A : Data} (orb : Orbit m A) : Alternatives h f := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  by_cases a : IsAlgebraic (L h 1) f.s
  · by_cases b : IsAlgebraic (L h 1) f.m
    · have pair : f.AlgebraicPair := ⟨a,b⟩
      have alg := f.acceleration_iff.mp pair
      refine .inr ⟨pair,stabilizes _ _ _ alg,(f.ell_algebraic pair).1,?_⟩
      by_cases ind : BaseIndependent h
      · refine .inl ⟨ind,?_⟩
        unfold intrinsic
        rw [degree_stabilizes _ _ _ alg,first_layer]
        exact degree_equal (v:=first_tuple δ (inc (curvature h)) (inc (shear h))) ind
      · refine .inr ⟨ind,small_cases ?_ (degree_three _ _ _ alg ind)⟩
        apply one_le_iff_pos.mpr
        apply pos_of_ne_zero
        intro hz
        obtain ⟨x,hx⟩ := intrinsic_free h orb
        exact hx ((trdeg_eq_zero_iff.mp hz).isAlgebraic x)
    · exact .inl (.inr b)
  · exact .inl (.inl a)

theorem measured_alternatives (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r)
    {A : Data} (orb : Orbit m A) :
    ∃ f, MeasuredFiber h f ∧ Alternatives h f := by
  obtain ⟨f,p,q,ep,eq,hp,hq,n,z,rest⟩ := fiber h rows orb.hasRegular
  exact ⟨f,⟨⟨p,q,ep,eq,hp,hq⟩,n,z,fiber_det h f ep eq hp hq,rest⟩,alternatives h f orb⟩

end QSR.Integration.Ord.AxisField
