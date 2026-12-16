import Assembly19

/-! A transcendental coordinate has a pole over its coefficient field.
Embed the local ring at zero by sending X to the reciprocal coordinate.
A dominating valuation ring must still take X to a nonunit. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open Polynomial
set_option maxHeartbeats 1200000

theorem place_over_field (E : Type*) {F : Type*} [Field E] [Field F] [Algebra E F]
    {x : F} (hx : ¬IsAlgebraic E x) :
    ∃ V : ValuationSubring F, (∀ y : E, algebraMap E F y ∈ V) ∧ x ∉ V := by
  have h0 : x ≠ 0 := fun eq => hx (eq.symm ▸ isAlgebraic_zero)
  have hi : Transcendental E x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  let ev : E[X] →+* F := (Polynomial.aeval x⁻¹).toRingHom
  have inj : Function.Injective ev := transcendental_iff_injective.mp hi
  let I : Ideal E[X] := RingHom.ker (Polynomial.evalRingHom (0:E))
  haveI : I.IsPrime := RingHom.ker_isPrime _
  have mem : (X : E[X]) ∈ I := by
    change Polynomial.eval 0 X = (0:E)
    exact eval_X
  have units : ∀ y : I.primeCompl, IsUnit (ev y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro z
    have eq : y.val = 0 := inj (z.trans (map_zero ev).symm)
    exact y.property (eq.symm ▸ I.zero_mem)
  let A := Localization.AtPrime I
  let i := algebraMap E[X] A
  let φ : A →+* F := IsLocalization.lift units
  have same (p : E[X]) : φ (i p) = ev p := IsLocalization.lift_eq units p
  obtain ⟨V,sub,localMap⟩ := IsLocalRing.exists_factor_valuationRing φ
  refine ⟨V,?_,?_⟩
  · intro y
    have eq : φ (i (C y)) = algebraMap E F y :=
      (same _).trans (Polynomial.aeval_C x⁻¹ y)
    exact eq ▸ sub (i (C y))
  · intro h
    have unit : IsUnit (i X) := by
      apply localMap.map_nonunit
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨x,h⟩,Subtype.ext ?_⟩
      change φ (i X) * x = 1
      rw [same,show ev X = x⁻¹ from Polynomial.aeval_X x⁻¹,inv_mul_cancel₀ h0]
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff A I X).mp unit) mem

theorem place_of_transcendental {F : Type*} [Field F] [Algebra ℂ F]
    (E : IntermediateField ℂ F) {x : F} (hx : ¬IsAlgebraic E x) :
    ∃ V : ValuationSubring F, (∀ y ∈ E, y ∈ V) ∧ x ∉ V := by
  obtain ⟨V,hV,hxV⟩ := place_over_field E hx
  exact ⟨V,fun y hy => hV ⟨y,hy⟩,hxV⟩

end QSR.Integration.Ord.AxisField
