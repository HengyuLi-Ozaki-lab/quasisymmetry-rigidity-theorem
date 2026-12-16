import Assembly108
/-! Change the two-weight bounds to the large-coordinate clock.
The denominator in the coefficient test is the square of Z. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8400000
set_option maxRecDepth 16000

private theorem rescaleG109 {A η Z : K} (ρ x : K) (n : ℕ)
    (na : A ≠ 0) (ne : η ≠ 0) :
    (ρ/η)^n*(A^2*η^n*x)/(A*Z)^2 = ρ^n*x/Z^2 := by
  rw [div_pow,mul_pow A,show ρ^n/η^n*(A^2*η^n*x) =
    A^2*((ρ^n/η^n*η^n)*x) by ring,div_mul_cancel₀ _ (pow_ne_zero n ne),
    mul_div_mul_left _ _ (pow_ne_zero 2 na)]

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem unitsG109 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let Z := big95 h i
    let ρ := Z/δ Z
    (∀ (n : ℕ) (x : Term55), check81 4 n (runCode x) = true →
      Reduces O (ρ^n*read55 h r x/Z^2) 0) ∧
    (∀ (n : ℕ) (x : Term55), check106 4 n (runCode x) = true →
      ρ^n*read55 h r x/Z^2 ∈ O) ∧
    (∀ wed n l, ρ^(n+l)*read55 h r (pair97 wed n l)/disc94 h r ∈ O) := by
  intro Z ρ
  letI : CharZero (ResidueField O) := co.characteristic
  have all := pairs97 h r chart
  obtain ⟨_,_,nb,nx',nd,hb,_,_,_,_,_,_,rZ,_,_,rate,_⟩ := chart
  have slots := slots81 h r co st tan hw hu nx hb nb
  have rr : Reduces O (η/ρ) d := by unfold ρ; rw [div_div_eq_mul_div]; exact rate
  have inv := rr.inv nd
  rw [inv_div] at inv
  have nAZ := pow_ne_zero 2 (mul_ne_zero two_ne_zero nx')
  have na := pow_ne_zero 2 (inv_ne_zero (show k h ≠ 0 from inc_ne (curvature_nonzero h)))
  have factor (n : ℕ) (x : K) :
      (ρ/η)^n*((k h)⁻¹^4*η^n*x)/((k h)⁻¹^2*big95 h i)^2 = ρ^n*x/Z^2 := by
    simpa only [← pow_mul,show 2*2=4 from rfl] using rescaleG109 (Z:=Z) ρ x n na tan.ne
  refine ⟨?_,?_,?_⟩
  · intro n x ok
    have q := ((inv.pow n).mul (low81 h r co st sm slots 4 n x ok)).div (rZ.pow 2) nAZ
    rwa [factor,mul_zero,zero_div] at q
  · intro n x ok
    have bound := bound106 h r co st sm slots 4 n x ok
    have q := ((inv.pow n).mul (Reduces.self (⟨_,bound⟩ : O))).div (rZ.pow 2) nAZ
    rw [← factor]
    exact as_member q
  intro wed n l
  have q := O.toSubring.mul_mem (as_member (inv.pow (n+l))) (all wed n l)
  rw [div_pow,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero (n+l) tan.ne)] at q
  exact q

end QSR.Integration.Ord.AxisField.Lower
