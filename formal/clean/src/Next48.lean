import Jets48

/-! A separate scale for the normalized third derivative allows a direct
residue calculation without proving integrality of that derivative first. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open IsLocalRing
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

section General
variable {F : Type} [Field F] {O : ValuationSubring F}

structure JerkChart (O : ValuationSubring F) (x : F) where
  w : O
  T : O
  ne : w ≠ 0
  scaled : (T:F) = (w:F)*x
  chart : w = 1 ∨ residue O w = 0 ∧ T = 1

theorem jerk_chart (O : ValuationSubring F) (x : F) : Nonempty (JerkChart O x) := by
  by_cases hx : x ∈ O
  · exact ⟨⟨1,⟨x,hx⟩,one_ne_zero,(one_mul _).symm,.inl rfl⟩⟩
  obtain ⟨w,one,nz,z⟩ := pole_inverse hx
  exact ⟨⟨w,1,nz,one.symm,.inr ⟨z,rfl⟩⟩⟩

theorem no_center_system [CharZero (ResidueField O)]
    {p q t : F} (c : FastChart O p q) (d : JerkChart O t) (zero : residue O c.U = 0)
    {x y i3 i4 j4 i5 j5 i6 : ResidueField O}
    (rows : CenterSystem (residue O c.e) (residue O d.w) (residue O c.V) (residue O d.T)
      x y i3 i4 j4 i5 j5 i6) : False := by
  rcases d.chart with a|⟨z,b⟩
  · rw [a,map_one] at rows
    exact no_limit (c.alternatives zero) (finite_center rows)
  · rw [z,b,map_one] at rows
    exact infinite_center rows

end General

open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

noncomputable def scaledJet (e w : K) (n : ℕ) (x : K) :=
  ((δ (k h))⁻¹)^n * e^(n-1) * w^((n-1)/2) * δ^[n] x

theorem measured_scale {O : ValuationSubring K} (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h)) :
    scaledJet h c.e d.w 2 (k h) = c.U ∧
    scaledJet h c.e d.w 2 (j h) = c.V ∧
    scaledJet h c.e d.w 3 (j h) = d.T := by
  rw [c.first,c.second,d.scaled]
  simp only [scaledJet,fastU,fastV,fastT,show 2-1=1 from rfl,show 3-1=2 from rfl,
    show 1/2=0 from rfl,show 2/2=1 from rfl,pow_one,pow_zero,mul_one]
  change _ * δ (δ (k h)) = _ ∧ _ * δ (δ (j h)) = _ ∧ _ * δ (δ (δ (j h))) = _
  exact ⟨by ring,by ring,by ring⟩

def CenterTransfer {O : ValuationSubring K} (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)) : Prop :=
  let J := scaledJet h c.e d.w
  let μ := putConstant p.base
  ∃ i3 i4 j4 i5 j5 i6 : ResidueField O,
    Reduces O (J 3 (k h)) i3 ∧ Reduces O (J 4 (k h)) i4 ∧ Reduces O (J 4 (j h)) j4 ∧
    Reduces O (J 5 (k h)) i5 ∧ Reduces O (J 5 (j h)) j5 ∧ Reduces O (J 6 (k h)) i6 ∧
    CenterSystem (residue O c.e) (residue O d.w) (residue O c.V) (residue O d.T)
      (μ ((m.b:ℂ)/m.a)) (μ ((m.lam:ℂ)/m.a)) i3 i4 j4 i5 j5 i6

def CenterTests : Prop :=
  ∀ (O : ValuationSubring K) (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
    residue O c.U = 0 → CenterTransfer h f p c d

theorem measured_center_failure (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) :
    ∃ (O : ValuationSubring K) (p : FastCenter h f O)
      (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h)),
      residue O c.U = 0 ∧ ¬ CenterTransfer h f p c d := by
  obtain ⟨O,p⟩ := measured_center h r f rows mf high
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨c⟩ := choose_fast_chart O (fastU h) (fastV h)
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  have z := measured_fast_zero h r f mf p c
  refine ⟨O,p,c,d,z,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,t⟩
  exact no_center_system c d z t

theorem pair_of_center (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : CenterTests h f) :
    f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have pair : f.AlgebraicPair := by
    by_contra bad
    obtain ⟨O,p,c,d,z,no⟩ :=
      measured_center_failure h r f rows mf (five_of_not_pair h r f rows mf bad)
    exact no (tests O p c d z)
  exact ⟨pair,(pair_iff_four h r f rows mf).mp pair,
    stabilizes _ _ _ (f.acceleration_iff.mp pair)⟩

end QSR.Integration.Ord.AxisField.Fast
