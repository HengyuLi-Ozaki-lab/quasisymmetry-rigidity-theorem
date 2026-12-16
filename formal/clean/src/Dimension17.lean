import Assembly16
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! A bound on the ordinary transcendence degree, including the
fraction-field step. There is no independence assumption on the list. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Cardinal
set_option maxHeartbeats 900000
variable {F : Type*} [Field F] [Algebra ℂ F]

theorem algebraic_preimage (S : Set F) :
    let L := IntermediateField.adjoin ℂ S
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (L.val ⁻¹' S)) L := by
  let L := IntermediateField.adjoin ℂ S
  let T : Set L := L.val ⁻¹' S
  let A := Algebra.adjoin ℂ T
  have contained (x : L) (hx : x ∈ A) : IsAlgebraic A x :=
    isAlgebraic_algebraMap (A:=L) (⟨x,hx⟩ : A)
  haveI : Algebra.IsAlgebraic A L := by
    constructor
    rintro ⟨x,hx⟩
    refine IntermediateField.adjoin_induction ℂ
      (p:=fun z hz => IsAlgebraic A (⟨z,hz⟩ : L)) ?_ ?_ ?_ ?_ ?_ hx
    · intro u hu
      apply contained
      exact Algebra.subset_adjoin (s:=T) hu
    · intro c
      exact contained _ (A.algebraMap_mem c)
    · exact fun _ _ _ _ ha hb => ha.add hb
    · exact fun _ _ ha => ha.inv
    · exact fun _ _ _ _ ha hb => ha.mul hb
  exact this

theorem adjoin_bound (S : Set F) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ S) ≤ #S := by
  let L := IntermediateField.adjoin ℂ S
  let T : Set L := L.val ⁻¹' S
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ T) L := algebraic_preimage S
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ T).trans
    (mk_preimage_of_injective L.val S L.val.injective)

theorem chart_bound (d : Derivation ℂ F F) (x y : F) (b : Bool) :
    Algebra.trdeg ℂ (Principal.chart d x y b) ≤ 7 := by
  apply (adjoin_bound _).trans
  let u := if b then d^[3] y else d^[3] x
  have eq : Principal.chartSet d x y b =
      {u,x,y,d x,d y,d (d x),d (d y)} := by
    ext t
    simp only [Principal.chartSet,finiteJets,Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq,u]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact .inl h
      interval_cases i <;> simp at h <;> tauto
    · rintro (h|h|h|h|h|h|h)
      · exact .inl h
      · exact .inr ⟨0,by decide,.inl h⟩
      · exact .inr ⟨0,by decide,.inr h⟩
      · exact .inr ⟨1,by decide,.inl h⟩
      · exact .inr ⟨1,by decide,.inr h⟩
      · exact .inr ⟨2,by decide,.inl h⟩
      · exact .inr ⟨2,by decide,.inr h⟩
  rw [eq]
  have add (a : F) (s : Set F) {n : Cardinal} (h : #s ≤ n) :
      #(insert a s : Set F) ≤ n + 1 :=
    mk_insert_le.trans (add_le_add_right h _)
  have card := add u _ (add x _ (add y _ (add (d x) _
    (add (d y) _ (add (d (d x)) _ (mk_singleton (d (d y))).le)))))
  norm_num at card
  exact card

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem dimension (h : Ready u m) {r : Remaining} (rows : m.CorrectRows r)
    {A : Data} (orb : Orbit m A) :
    1 ≤ Algebra.trdeg ℂ (intrinsic h) ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 7 := by
  constructor
  · apply one_le_iff_pos.mpr
    apply pos_of_ne_zero
    intro hz
    obtain ⟨x,hx⟩ := intrinsic_free h orb
    exact hx ((trdeg_eq_zero_iff.mp hz).isAlgebraic x)
  · obtain ⟨b,eq⟩ := (seven h rows orb.hasRegular).2
    rw [eq]
    exact chart_bound _ _ _ _

end QSR.Integration.Ord.AxisField
