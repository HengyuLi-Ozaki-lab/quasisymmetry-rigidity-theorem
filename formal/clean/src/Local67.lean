import LocalFraction67

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
open scoped nonZeroDivisors
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
  {M L : IntermediateField ℂ F}

/-- A finite module generating set suffices to generate the image as a ring over R. -/
theorem finite_span67 (R : Subring F) {A : Type} [CommRing A] [Algebra R A]
    [Module.Finite R A] (φ : A →+* F) (comm : ∀ x : R, φ (algebraMap R A x) = x)
    (mem : ∀ z, φ z ∈ M ∧ φ z ∈ O) :
    ∃ s : Finset F, (∀ x ∈ s, x ∈ M ∧ x ∈ O) ∧
      ∀ z, φ z ∈ Subring.closure ((R : Set F) ∪ ↑s) := by
  classical
  obtain ⟨t,ht⟩ := Module.Finite.fg_top (R:=R) (M:=A)
  let S := Subring.closure ((R : Set F) ∪ (↑(t.image φ) : Set F))
  refine ⟨t.image φ,?_,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact mem z
  intro z
  have span : z ∈ Submodule.span R (↑t : Set A) := by rw [ht]; exact Submodule.mem_top
  refine Submodule.span_induction (p:=fun a _ => φ a ∈ S) ?_ ?_ ?_ ?_ span
  · intro a ha
    exact Subring.subset_closure (Or.inr (Finset.mem_image_of_mem _ ha))
  · change φ 0 ∈ S
    rw [map_zero]
    exact S.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact S.add_mem hx hy
  · intro a x _ hx
    rw [Algebra.smul_def,map_mul,comm]
    exact S.mul_mem (Subring.subset_closure (Or.inl a.property)) hx

theorem local67 (R : Subring F) (ded : IsDedekindDomain R)
    (le : ∀ x ∈ R, x ∈ L) (ro : ∀ x ∈ R, x ∈ O)
    (frac : ∀ x ∈ L, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a/b)
    (fin : FiniteOver M L) :
    ∃ s : Finset F, (∀ x ∈ s, x ∈ M ∧ x ∈ O) ∧
      ∀ x ∈ M, x ∈ O → ∃ a b : F, a ∈ Subring.closure ((R : Set F) ∪ ↑s) ∧
        b ∈ Subring.closure ((R : Set F) ∪ ↑s) ∧ b ≠ 0 ∧ b⁻¹ ∈ O ∧ x = a/b := by
  obtain ⟨_,_,W,rfl,fd⟩ := fin
  let i : R →+* L := Subring.inclusion (show R ≤ L.toSubfield.toSubring from fun x hx => le x hx)
  letI : Algebra R L := i.toAlgebra
  letI : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr
    (fun x y h => Subtype.ext (congrArg (fun z : L => (z:F)) h))
  letI : IsFractionRing R L := IsFractionRing.of_field R L (by
    intro x
    obtain ⟨a,ha,b,hb,_,eq⟩ := frac x x.property
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,Subtype.ext eq⟩)
  letI : Algebra R W := ((algebraMap L W).comp i).toAlgebra
  letI : IsScalarTower R L W := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let A := integralClosure R W
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain R L W
  letI : IsFractionRing A W := IsIntegralClosure.isFractionRing_of_finite_extension R L W A
  letI : Module.Finite R A := IsIntegralClosure.finite R L W A
  let φ := W.val.toRingHom
  let ψ := φ.comp (algebraMap A W)
  let iO : R →+* O := Subring.inclusion (show R ≤ O.toSubring from fun x hx => ro x hx)
  have inside (z : A) : ψ z ∈ O := by
    have hz : IsIntegral R (algebraMap A W z) := z.property
    have test : IsIntegral O (ψ z) := IsIntegral.map_of_comp_eq iO φ (by rfl) hz
    obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp test
    rw [← hu]
    exact u.property
  have comm : ∀ x : R, ψ (algebraMap R A x) = x := fun _ => rfl
  obtain ⟨s,hs,hgen⟩ := finite_span67 (O:=O) (M:=W.restrictScalars ℂ) R ψ comm
    (fun z => ⟨(algebraMap A W z).property,inside z⟩)
  refine ⟨s,hs,?_⟩
  intro x hx xo
  obtain ⟨a,b,nb,ib,eq⟩ := local_fraction67 A (O:=O) φ inside (⟨x,hx⟩ : W) xo
  exact ⟨ψ a,ψ b,hgen a,hgen b,nb,ib,eq⟩

end QSR.Integration.Ord.AxisField.Lower
