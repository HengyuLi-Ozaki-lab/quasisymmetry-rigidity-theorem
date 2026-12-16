import Head54
import Tail54
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}


variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

noncomputable def curvatureRatio (n : ℕ) : K := δ^[n] (k h) / k h

noncomputable def velocityHead : K :=
  rawHead (algebraMap ℂ K (m.a:ℂ)) (algebraMap ℂ K (m.b:ℂ)) (algebraMap ℂ K (m.lam:ℂ))
    (k h) (j h) (δ (j h)) (X h) (curvatureRatio h 2) (curvatureRatio h 3)
    (curvatureRatio h 4) (δ (δ (j h))) (δ (δ (δ (j h))))

noncomputable def velocityTail (c : ℕ → K) : K :=
  rawTail c (X h) (curvatureRatio h 2) (curvatureRatio h 3)
    (curvatureRatio h 4) (δ (δ (j h))) (δ (δ (δ (j h)))) (δ (δ (δ (δ (j h)))))

theorem measured_head (hx : X h ≠ 0) (e : K) :
    ((X h)⁻¹)^6*e^4*velocityHead h = measuredG h e := by
  unfold velocityHead
  rw [head_scaled _ _ _ _ _ _ _ _ _ _ _ _ _ hx]
  unfold measuredG
  dsimp only
  unfold curvatureRatio normJet
  simp only [← mul_div_assoc,show 2-1=1 from rfl,pow_one,show 3-1=2 from rfl,show 4-1=3 from rfl]

theorem fits_ratio {e : O} {n : ℕ} {v : ResidueField O} (jet : CurvJet h e n v) :
    Fits O (X h)⁻¹ e n (n-1) (curvatureRatio h n) := by
  obtain ⟨z,eq,_⟩ := jet
  unfold Fits curvatureRatio
  rw [← mul_div_assoc]
  exact eq ▸ z.property

theorem measured_tail (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {v : ResidueField O} (jet : CurvJet h e 2 v)
    (c : ℕ → K) (hc : ∀ n, c n ∈ O) :
    ((X h)⁻¹)^5*(e:K)^4*velocityTail h c ∈ O := by
  obtain ⟨i,q,hi,hq,_,_⟩ := velocity_pivots h r rows branch base out small jet
  obtain ⟨d2,d3,d4⟩ := measured_shear h branch base out small jet hi
  have ht : (X h)⁻¹ ∈ O := by
    obtain ⟨z,eq,_⟩ := small
    exact eq ▸ z.property
  have hx : X h ≠ 0 := fun eq => out (eq.symm ▸ O.zero_mem)
  refine tail_scaled ht e.property hc ?_ (fits_ratio h jet) (fits_ratio h hi)
    (fits_ratio h hq) ?_ ?_ d4
  · simpa only [Fits,pow_zero,pow_one,mul_one,inv_mul_cancel₀ hx] using O.one_mem
  · simpa only [Fits,pow_zero,pow_one,mul_one] using d2
  · simpa only [Fits,pow_one] using d3

theorem main_nonzero (rows : FieldRows h r) (branch : VelocityThree h)
    (c : ℕ → K) (hc : ∀ n, c n ∈ Coefficients h) :
    velocityHead h + velocityTail h c ≠ 0 := by
  obtain ⟨O,e,v,base,out,small,_,jet,chart⟩ := strict_spot h branch
  have hx : X h ≠ 0 := fun eq => out (eq.symm ▸ O.zero_mem)
  have z := measured_tail h r rows branch base out small jet c (fun n => base _ (hc n))
  intro eq
  apply no_small_g h r rows branch base out small jet chart
  refine ⟨_,O.neg_mem _ z,?_⟩
  rw [← measured_head h hx,eq_neg_of_add_eq_zero_left eq]
  ring

end QSR.Integration.Ord.AxisField.Lower
