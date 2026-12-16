import PeriodLaurent50
import PeriodShear50

/-! At a curvature pole with U small, the real shear has opposite
nonzero values at the paired time ends. This excludes every finite
Laurent shear in the rational clock regime. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Time
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {O : ValuationSubring K} {z : K} {c : ℂ} {h : Ready u m}

private theorem imaginary_end {b : ℂ} (sq : b^2 = -(m.a:ℂ)*m.b) :
    b ≠ 0 ∧ starRingEnd ℂ b = -b ∧ starRingEnd ℂ b ≠ b := by
  have ne : starRingEnd ℂ b ≠ b := by
    intro eq
    have i := congrArg Complex.im eq
    rw [Complex.conj_im] at i
    have iz : b.im = 0 := by linarith
    have r := congrArg Complex.re sq
    simp only [pow_two,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,iz] at r
    nlinarith [m.laws.elliptic,sq_nonneg b.re]
  have q : (starRingEnd ℂ b)^2 = b^2 := by
    rw [← map_pow,sq,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_ofReal]
  refine ⟨?_,(sq_eq_sq_iff_eq_or_eq_neg.mp q).resolve_left ne,ne⟩
  rintro rfl
  exact ne (map_zero _)

theorem paired_ends (g : ClockPlace O z c) (sym : conjugateK z = z⁻¹)
    (hj : j h ∈ IntermediateField.adjoin ℂ {z}) (out : k h^2 ∉ O)
    (tiny : Reduces O (AxisField.Lower.U h) 0) :
    (∃ b : ℂ, b ≠ 0 ∧ b^2 = -(m.a:ℂ)*m.b ∧
      Reduces O (AxisField.Lower.W h) (putConstant g.base b) ∧
      Reduces (O.comap conjugateK) (AxisField.Lower.W h)
        (putConstant (g.opposite sym).base (-b))) ∧
    ∀ p q : Polynomial ℂ, AxisField.Lower.W h ≠
      Polynomial.aeval z p + Polynomial.aeval (z⁻¹) q := by
  obtain ⟨b,r,_,sq⟩ := g.shear_limit hj out tiny
  have real : conjugateK (AxisField.Lower.W h) = AxisField.Lower.W h :=
    conjugateK_real (a:=scaled h) (g:=Pivot.W m) (fun _ => rfl)
  obtain ⟨nz,fb,ne⟩ := imaginary_end (m:=m) sq
  have other := g.anti_reduces sym real r
  refine ⟨⟨b,nz,sq,r,by rwa [← fb]⟩,?_⟩
  intro p q sum
  have inside : AxisField.Lower.W h ∈ O := by
    obtain ⟨a,e,_⟩ := r
    exact e ▸ a.property
  obtain ⟨v,hv⟩ := g.laurent_constant sym real inside p q sum
  rw [hv] at r other
  have e1 := (putConstant g.base).injective (r.unique (g.base.specialize v))
  have e2 := (putConstant (g.opposite sym).base).injective (other.unique ((g.opposite sym).base.specialize v))
  exact ne (e2.trans e1.symm)

variable {A : Data} {P : ℝ}

theorem measured_clock_end (o : Obstruction h A P)
    (hk : k h^2 ∈ IntermediateField.adjoin ℂ {circle P})
    (hj : j h ∈ IntermediateField.adjoin ℂ {circle P}) :
    ∃ (O : ValuationSubring K) (g : ClockPlace O (circle P) (frequency P)),
      ClockPlace (O.comap conjugateK) (circle P)⁻¹ (-(frequency P)) ∧
      (k h^2 ∉ O →
        (∃ n : ℤ, n < 0 ∧ Reduces O (δ (k h^2) / k h^2)
          (putConstant g.base ((n:ℂ)*frequency P))) ∧
        (AxisField.Lower.W h ∉ O →
          Reduces O (2*AxisField.Lower.U h / (AxisField.Lower.W h)^2) (-1) ∧
          AxisField.Lower.U h ∉ O) ∧
        (Reduces O (AxisField.Lower.U h) 0 →
          ∀ p q : Polynomial ℂ, AxisField.Lower.W h ≠
            Polynomial.aeval (circle P) p + Polynomial.aeval (circle P)⁻¹ q)) := by
  obtain ⟨O,g⟩ := clock_place (parameter_transcendental o hk hj) (wave_derivative (frequency P))
  exact ⟨O,g,g.opposite (circle_conjugate P),fun out =>
    ⟨g.pole_rate hk out,g.shear_pole hj out,
      fun tiny => (paired_ends g (circle_conjugate P) hj out tiny).2⟩⟩

end QSR.Integration.Ord.AxisField.Time
