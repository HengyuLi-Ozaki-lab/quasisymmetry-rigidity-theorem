import QSR.Release2.a3_divergence.divergence_estimate_local

/-! Simultaneous estimates for operators sharing a phase and neighborhood.
The constants depend only on numerical bounds common to the entire family. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth Set

/-- The drift bound controls the squared norm of (v - div A, z), where v
and z are the first-order and zeroth-order coefficients in nondivergence form. -/
theorem uniform_full_estimate_explicit {ι : Type*} (A : ι→MatrixField) (v : ι→VectorField)
    (z : ι→Smooth) (φ : Smooth) (O : Set V) {M K H : ℝ} (kn : 0≤K)
    (sym : ∀ ρ,Symmetric (A ρ)) (bounds : ∀ ρ,CompensatedBounds (A ρ) φ O M K)
    (drift : ∀ ρ,∀ x∈O,coefficientSq (fun j => v ρ j-columnDrift (A ρ) j) (z ρ) x≤H) :
    let C := 4*(4+4*K)
    let T := max (max 1 (2*(K+M^2))) (C*H)
    0<C ∧ 1≤T ∧ ∀ ρ,∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ t≥T,
      t^3*weighted t φ (square f)+t*weighted t φ (gradSq f)≤
        C*weighted t φ (square (fullOperator (A ρ) (v ρ) (z ρ) f)) := by
  intro C T
  refine ⟨by dsimp [C]; positivity,(le_max_left ..).trans (le_max_left ..),?_⟩
  intro ρ f cf sub t ht
  have lt₀ : max 1 (2*(K+M^2))≤t := (le_max_left ..).trans ht
  have t1 : 1≤t := (le_max_left ..).trans lt₀
  have h := bounds ρ
  have div := physical_divergence_estimate (A ρ) (sym ρ) φ f cf sub t1 kn
    ((le_max_right ..).trans lt₀) h.gradient h.mass (fun x hx => (abs_le.mp (h.zeroth x hx)).2) h.upper
  exact absorb_lower_terms (A ρ) (v ρ) (z ρ) φ f cf t1 (by positivity) ((le_max_right ..).trans ht)
    (fun x hx => drift ρ x (sub hx)) div

theorem uniform_full_estimate {ι : Type*} (A : ι→MatrixField) (v : ι→VectorField)
    (z : ι→Smooth) (φ : Smooth) (O : Set V) {M K H : ℝ} (kn : 0≤K)
    (sym : ∀ ρ,Symmetric (A ρ)) (bounds : ∀ ρ,CompensatedBounds (A ρ) φ O M K)
    (drift : ∀ ρ,∀ x∈O,coefficientSq (fun j => v ρ j-columnDrift (A ρ) j) (z ρ) x≤H) :
    ∃ C T : ℝ,0<C ∧ 1≤T ∧ ∀ ρ,∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ t≥T,
      t^3*weighted t φ (square f)+t*weighted t φ (gradSq f)≤
        C*weighted t φ (square (fullOperator (A ρ) (v ρ) (z ρ) f)) :=
  ⟨_,_,uniform_full_estimate_explicit A v z φ O kn sym bounds drift⟩

#print axioms uniform_full_estimate_explicit
#print axioms uniform_full_estimate
end QSR.Divergence
