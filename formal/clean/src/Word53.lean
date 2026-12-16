import Assembly52

/-! The second (curvature-acceleration) weight of each positive-order jet
is one less than its velocity weight. This also handles the pole chart. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 240000

theorem SpeedWord.weighted_bound {F : Type} [Field F] [Algebra ℂ F]
    {E : IntermediateField ℂ F} {O : ValuationSubring F} {x z t e : F}
    {n : ℕ} {d : Derivation ℂ F F} (p : SpeedWord E d x n z)
    (base : ∀ a ∈ E, a ∈ O) (ht : t ∈ O) (he : e ∈ O)
    (jets : ∀ i : ℕ, 0 < i → i ≤ n → t^i * e^(i-1) * d^[i] x ∈ O) :
    t^n * e^(n-1) * z ∈ O := by
  induction p with
  | base n h =>
    exact O.mul_mem _ _ (O.mul_mem _ _ (O.pow_mem ht _) (O.pow_mem he _)) (base _ h)
  | jet i hi => exact jets i hi le_rfl
  | add _ _ ih ig =>
    rw [mul_add]
    exact O.add_mem _ _ (ih jets) (ig jets)
  | @mul n m z y _ _ ih ig =>
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show n-1+(m-1) ≤ n+m-1 by omega)
    have prod := O.mul_mem _ _ (ih (fun i hi le => jets i hi (by omega)))
      (ig (fun i hi le => jets i hi (by omega)))
    have eq : t^(n+m)*e^(n+m-1)*(z*y) =
        (t^n*e^(n-1)*z)*(t^m*e^(m-1)*y)*e^l := by
      rw [hl,pow_add,pow_add,pow_add]
      ring
    rw [eq]
    exact O.mul_mem _ _ prod (O.pow_mem he _)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem measured_shear (h : Ready u m) (branch : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {R I : ResidueField O} (jet : CurvJet h e 2 R) (hi : CurvJet h e 3 I) :
    (X h)⁻¹ * δ (δ (j h)) ∈ O ∧
    ((X h)⁻¹)^2*(e:K)*δ (δ (δ (j h))) ∈ O ∧
    ((X h)⁻¹)^3*(e:K)^2*δ (δ (δ (δ (j h)))) ∈ O := by
  have ht : (X h)⁻¹ ∈ O := by
    obtain ⟨a,eq,_⟩ := small
    exact eq ▸ a.property
  have bound (n : ℕ) (hn : n ≤ 3) :
      ((X h)⁻¹)^n*(e:K)^(n-1)*δ^[n] (δ (j h)) ∈ O := by
    apply (iterate_word (coeff_linear h branch (.speed _ _))
      (coeff_coords h).2.2.2.1 n).weighted_bound base ht e.property
    intro i pos le
    have low : i ≤ 3 := le.trans hn
    interval_cases i
    · exact curv_one h base out e
    · exact curv_mem h base jet
    · exact curv_mem h base hi
  refine ⟨?_,?_,bound 3 le_rfl⟩
  · have b := bound 1 (by decide)
    rw [pow_one,show 1-1=0 from rfl,pow_zero,mul_one] at b
    exact b
  · have b := bound 2 (by decide)
    rw [show 2-1=1 from rfl,pow_one] at b
    exact b

end QSR.Integration.Ord.AxisField.Lower
