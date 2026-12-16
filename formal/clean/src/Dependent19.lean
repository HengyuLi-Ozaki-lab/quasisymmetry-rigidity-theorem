import Tower19

/-! Non-dominance is tested on just the first derivatives in the
ambient fraction field, even in the presence of coincidences. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Cardinal
variable {F : Type} [Field F] [Algebra ℂ F]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

theorem degree_or_basis {n : ℕ} {E : Type} [Field E] [Algebra ℂ E]
    (w : Fin (n+1) → E) [Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) E]
    (lt : (n : Cardinal) < Algebra.trdeg ℂ E) : AlgebraicIndependent ℂ w := by
  have card : #(Fin (n+1)) ≤ Algebra.trdeg ℂ E := by
    rw [mk_fin,Nat.cast_add,Nat.cast_one,← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt lt
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ w card).1

theorem drop_of_image {n : ℕ} {E : Type} [Field E] [Algebra ℂ E]
    (w : Fin (n+1) → E) [Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) E]
    (f : E →ₐ[ℂ] F) (dep : ¬ AlgebraicIndependent ℂ (f ∘ w)) :
    Algebra.trdeg ℂ E ≤ (n : Cardinal) := by
  by_contra! lt
  exact dep ((degree_or_basis w lt).map' f.injective)

theorem degree_drop {n : ℕ} {v : Fin (n+1) → F} (dep : ¬ AlgebraicIndependent ℂ v) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range v)) ≤ (n : Cardinal) := by
  let E := IntermediateField.adjoin ℂ (Set.range v)
  let w : Fin (n+1) → E := fun i =>
    ⟨v i,IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have eq : Set.range w = E.val ⁻¹' Set.range v := by
    ext z
    exact ⟨fun ⟨i,hi⟩ => ⟨i,congrArg E.val hi⟩,
      fun ⟨i,hi⟩ => ⟨i,Subtype.ext hi⟩⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range w)) E := by
    rw [eq]
    exact algebraic_preimage (Set.range v)
  have eqw : E.val ∘ w = v := funext fun _ => rfl
  exact drop_of_image w E.val (eqw.symm ▸ dep)

variable (d : Derivation ℂ F F) (x y : F)

def first_tuple : Fin 4 → F := ![x,y,d x,d y]

theorem first_layer : layer d x y 1 =
    IntermediateField.adjoin ℂ (Set.range (first_tuple d x y)) := by
  unfold layer
  congr 1
  ext z
  constructor
  · rintro ⟨i,hi,hi'⟩
    interval_cases i
    · rcases hi' with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rcases hi' with rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0, by decide,.inl rfl⟩
    · exact ⟨0, by decide,.inr rfl⟩
    · exact ⟨1, by decide,.inl rfl⟩
    · exact ⟨1, by decide,.inr rfl⟩

theorem degree_three (alg : Acceleration d x y 1)
    (dep : ¬ AlgebraicIndependent ℂ (first_tuple d x y)) :
    Algebra.trdeg ℂ (generated d x y) ≤ 3 := by
  rw [degree_stabilizes d x y alg,first_layer]
  simpa only [Nat.cast_ofNat] using (degree_drop (n:=3) dep)

end QSR.Integration.Ord.AxisField
