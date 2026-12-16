import Physical67
import Finite67
import Local67
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ : F}

theorem finite_extension67 {E : IntermediateField ℂ F} (t : F)
    (inc : ∀ x ∈ E, x ∈ O) (tn : t ≠ 0) (small : Reduces O t 0)
    (dt : μ*D t/t ∈ O) (de : ∀ x ∈ E, μ*D x ∈ O)
    (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ)
    (fin : FiniteOver M L) : ∀ x ∈ M, μ*D x/x ∈ O := by
  have co : ConstantsIn O := fun c => inc _ (E.algebraMap_mem c)
  obtain ⟨R,ded,rl,ro,frac⟩ := polynomial_ring67 t inc small eq
  obtain ⟨s,ms,rep⟩ := local67 R ded rl ro frac fin
  have base := base_log67 D μ t inc tn small dt de eq
  exact log_from_generators67 co fin.1 fin.2.1 base R rl ro s ms rep

open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def Controlled67 (O : ValuationSubring K) : Prop :=
  ∀ μ : K, μ ∈ O → μ * X h ∈ O → μ * δ (U h) ∈ O →
    ∀ z ∈ intrinsic h, μ * δ z / z ∈ O

theorem physical_log67 (O : ValuationSubring K)
    (inc : ∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), x ∈ O)
    (small : Reduces O (k h)⁻¹ 0)
    (fin : FiniteOver (intrinsic h) (Coefficients h)) : Controlled67 h O := by
  intro μ hm hx hu
  obtain ⟨de,dt⟩ := physical_rates67 h inc small hm hx hu
  exact finite_extension67 (k h)⁻¹ inc (inv_ne_zero (inc_ne (curvature_nonzero h)))
    small dt de (physical_eq67 h) fin

def Pole67 : Prop :=
  let E := IntermediateField.adjoin ℂ (Set.range ![W h,U h])
  ∃ (O : ValuationSubring K) (base : ∀ z ∈ E, z ∈ O),
    k h ∉ O ∧ Reduces O (k h)⁻¹ 0 ∧ Controlled67 h O ∧
    let u : Fin 2 → E := fun i => ⟨![W h,U h] i,
      IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
    ∀ p : MvPolynomial (Fin 2) ℂ, reduceBase base (MvPolynomial.aeval u p) = 0 → p = 0

theorem measured_pole67 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Pole67 h := by
  obtain ⟨_,⟨O,inc,out,small,free⟩,fin⟩ := curvature_three h r rows f mf rank
  exact ⟨O,inc,out,small,physical_log67 h O inc small fin,free⟩

end QSR.Integration.Ord.AxisField.Lower
