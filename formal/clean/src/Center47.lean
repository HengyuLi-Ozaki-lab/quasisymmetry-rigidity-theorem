import Assembly44

/-! Simultaneous specialization of independent coordinates to prescribed complex constants.
The valuation dominates the localization at the evaluation ideal. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open MvPolynomial
set_option maxHeartbeats 1200000

theorem place_center {F : Type} [Field F] [Algebra ℂ F] {ι : Type} {y : ι → F}
    (ind : AlgebraicIndependent ℂ y) (b : ι → ℂ) :
    ∃ V : ValuationSubring F, (∀ x : ℂ, algebraMap ℂ F x ∈ V) ∧
      ∀ i, ∃ w : V, (w:F) = y i - algebraMap ℂ F (b i) ∧ IsLocalRing.residue V w = 0 := by
  let ev : MvPolynomial ι ℂ →+* F := (MvPolynomial.aeval y).toRingHom
  have inj : Function.Injective ev := ind
  let I : Ideal (MvPolynomial ι ℂ) := RingHom.ker (MvPolynomial.eval b)
  haveI : I.IsPrime := RingHom.ker_isPrime _
  have units : ∀ p : I.primeCompl, IsUnit (ev p) := by
    intro p
    apply isUnit_iff_ne_zero.mpr
    intro z
    have eq : p.val = 0 := inj (z.trans (map_zero ev).symm)
    exact p.property (eq.symm ▸ I.zero_mem)
  let A := Localization.AtPrime I
  let i := algebraMap (MvPolynomial ι ℂ) A
  let φ : A →+* F := IsLocalization.lift units
  have same (p : MvPolynomial ι ℂ) : φ (i p) = ev p := IsLocalization.lift_eq units p
  obtain ⟨V,sub,localMap⟩ := IsLocalRing.exists_factor_valuationRing φ
  refine ⟨V,?_,?_⟩
  · intro x
    have eq : φ (i (C x)) = algebraMap ℂ F x :=
      (same _).trans (MvPolynomial.aeval_C y x)
    exact eq ▸ sub (i (C x))
  · intro a
    let p : MvPolynomial ι ℂ := X a - C (b a)
    have mem : p ∈ I := by
      change MvPolynomial.eval b (X a - C (b a)) = 0
      rw [map_sub, eval_X, eval_C, sub_self]
    refine ⟨⟨φ (i p),sub (i p)⟩,?_,?_⟩
    · change φ (i p) = _
      rw [same]
      change MvPolynomial.aeval y (X a - C (b a) : MvPolynomial ι ℂ) = _
      rw [map_sub,aeval_X,aeval_C]
    · apply (IsLocalRing.residue_eq_zero_iff _).mpr
      intro h
      have unit : IsUnit (i p) := localMap.map_nonunit _ h
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff A I p).mp unit) mem

end QSR.Integration.Ord.AxisField
