import Rate27
import Total27
import Affine27

/-! The genuine R equation forces the scaled radial acceleration to
vanish in the residue field. The remaining rows are still premises. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet IsLocalRing
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 1400000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {r : Remaining}

def RadialBound (f : Fiber δ (inc (curvature h)) (inc (shear h))) : Prop :=
  ∀ O : ValuationSubring K, (∀ x ∈ L h 1, x ∈ O) →
    ∀ c : Scale O f.s f.m, (c.e : K)*δ f.s ∈ O

theorem measured_radial (idn : Identification m r (Lead.system m.a m.b m.lam r))
    (eq : ∀ s, (Lead.system m.a m.b m.lam r).rowR (jet m s) = 0)
    {f : Fiber δ (inc (curvature h)) (inc (shear h))}
    (mf : MeasuredFiber h f) : RadialBound h f := by
  intro O EV c
  obtain ⟨red,a,mem,ha⟩ := affine_low h (Lead.par m r) m.a_ne EV c.e.property
    (f.scaled_base EV c)
  obtain ⟨z,lead,rate⟩ := measured_total h idn eq mf red
  apply f.scaled_radial EV c lead
  rw [rate a ha,mul_neg]
  exact neg_mem mem

def HigherRows (f : Fiber δ (inc (curvature h)) (inc (shear h))) : Prop :=
  ∀ (O : ValuationSubring K) (EV : ∀ x ∈ L h 1, x ∈ O) (c : Scale O f.s f.m),
    (∃ a b : O, ((c.e : K)^2 * f.ell)^2 + (a : K)*((c.e : K)^2 * f.ell) + (b : K) = 0) ∧
    ∀ l w : O, (l : K) = (c.e : K)^2 * f.ell →
      (w : K) = (c.e : K)^2 * δ f.s → residue O w = 0 → f.Residuals EV c l w

theorem pole_rows_of_higher {f : Fiber δ (inc (curvature h)) (inc (shear h))}
    (rate : RadialBound h f) (high : HigherRows h f) : f.PoleRows := by
  intro O EV c
  obtain ⟨eq,faces⟩ := high O EV c
  exact ⟨⟨eq,f.scaled_small c (rate O EV c)⟩,faces⟩

theorem measured_cases (idn : Identification m r (Lead.system m.a m.b m.lam r))
    (eq : ∀ s, (Lead.system m.a m.b m.lam r).rowR (jet m s) = 0)
    {f : Fiber δ (inc (curvature h)) (inc (shear h))}
    (mf : MeasuredFiber h f) (alts : Alternatives h f) (high : HigherRows h f) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ f.ell ∈ L h 2 ∧
    ((BaseIndependent h ∧ Algebra.trdeg ℂ (intrinsic h) = 4) ∨
      (¬BaseIndependent h ∧ (Algebra.trdeg ℂ (intrinsic h) = 1 ∨
        Algebra.trdeg ℂ (intrinsic h) = 2 ∨ Algebra.trdeg ℂ (intrinsic h) = 3))) :=
  measured_of_pole_rows h alts (pole_rows_of_higher h (measured_radial h idn eq mf) high)

end QSR.Integration.Ord.AxisField
