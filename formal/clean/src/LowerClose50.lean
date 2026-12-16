import LowerReal50
import LowerFive50

/-! A speed chart with sequential transfer conditions. No high jet is
postulated integral before meeting the corresponding pivot. On the
infinite chart, the last two fifth-jet conditions are unnecessary. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

def CurvJet (e : O) (n : ℕ) (i : ResidueField O) : Prop :=
  Reduces O (normJet h e n (k h) / k h) i

def Vanish (e : O) (n : ℕ) : Prop :=
  Reduces O (normJet h e n (j h)) 0

def ResidueTransfer (e : O) (r : ResidueField O) : Prop :=
  let E := residue O e
  (Vanish h e 3 → ∃ i, CurvJet h e 3 i ∧ RowP E r i) ∧
  (∀ i, CurvJet h e 3 i → Vanish h e 4 → ∃ p, CurvJet h e 4 p ∧ RowDP E r i p) ∧
  (∀ i p, CurvJet h e 3 i → CurvJet h e 4 p → Vanish h e 4 →
    ∃ x y z, RowG E r i p x y z) ∧
  (E = 1 → ∀ i p, CurvJet h e 3 i → CurvJet h e 4 p → Vanish h e 5 →
    ∃ q, CurvJet h e 5 q ∧ RowDDP E r i p q) ∧
  (E = 1 → ∀ i p q, CurvJet h e 3 i → CurvJet h e 4 p → CurvJet h e 5 q →
    Vanish h e 5 → ∃ x y z, RowDG E r i p q x y z)

theorem curv_mem (base : ∀ z ∈ Coefficients h, z ∈ O) {e : O} {n : ℕ} {i : ResidueField O}
    (jet : CurvJet h e n i) : normJet h e n (k h) ∈ O := by
  obtain ⟨x,v,_⟩ := jet
  have mem := O.mul_mem _ _ x.property (base _ (coeff_coords h).1)
  have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rwa [v,div_mul_cancel₀ _ nz] at mem

theorem curv_one (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O)
    (e : O) : normJet h e 1 (k h) ∈ O := by
  have nz : X h ≠ 0 := by rintro h0;exact out (h0.symm ▸ O.zero_mem)
  have dk : δ (k h) = X h * k h := (div_mul_cancel₀ _
    (show k h ≠ 0 from inc_ne (curvature_nonzero h))).symm
  change (X h)⁻¹^1*(e:K)^0*δ (k h) ∈ O
  rw [pow_one,pow_zero,mul_one,dk,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  exact base _ (coeff_coords h).1

theorem speed_failure (branch : VelocityThree h) (base : ∀ z ∈ Coefficients h, z ∈ O)
    (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    (e : O) (r : ResidueField O) (jet : CurvJet h e 2 r)
    (chart : residue O e = 1 ∨ residue O e = 0 ∧ r = 1) :
    ¬ ResidueTransfer h e r := by
  letI : CharZero (ResidueField O) := residue_charZero base
  rintro ⟨a,b,g,c,dg⟩
  have one := curv_one h base out e
  have two := curv_mem h base jet
  have v3 : Vanish h e 3 := by
    apply shear_zero h branch base small e 2
    intro i hi le
    interval_cases i
    · exact one
    · exact two
  obtain ⟨i,i3,r3⟩ := a v3
  have v4 : Vanish h e 4 := by
    apply shear_zero h branch base small e 3
    intro n hi le
    interval_cases n
    · exact one
    · exact two
    · exact curv_mem h base i3
  obtain ⟨p,i4,r4⟩ := b i i3 v4
  obtain ⟨x,y,z,gr⟩ := g i p i3 i4 v4
  rcases chart with finite|⟨zero,rfl⟩
  · have v5 : Vanish h e 5 := by
      apply shear_zero h branch base small e 4
      intro n hi le
      interval_cases n
      · exact one
      · exact two
      · exact curv_mem h base i3
      · exact curv_mem h base i4
    obtain ⟨q,i5,r5⟩ := c finite i p i3 i4 v5
    obtain ⟨a',b',c',dgr⟩ := dg finite i p q i3 i4 i5 v5
    rw [finite] at r3 r4 r5 gr dgr
    have ga := obstruction_g r3 r4 gr
    have gb := obstruction_dg r3 r4 r5 dgr
    have bad : (15243564640:ResidueField O) = 0 := by
      linear_combination
        (2230751352*r^4 - 10609052871*r^3 + 18114192101*r^2 - 19575207115*r + 12005012765)*ga +
        (-371791892*r^3 + 1071065681*r^2 - 1030148026*r - 1704696669)*gb
    norm_num at bad
  · rw [zero] at r3 r4 gr
    exact impossible_zero r3 r4 gr

theorem velocity_obstruction (branch : VelocityThree h) :
    ∃ (O : ValuationSubring K) (e : O) (r : ResidueField O),
      (∀ z ∈ Coefficients h, z ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0 ∧
      e ≠ 0 ∧ CurvJet h e 2 r ∧ (residue O e = 1 ∨ residue O e = 0 ∧ r = 1) ∧
      Reduces O (δ (δ (j h)) / X h^2) 0 ∧ ¬ ResidueTransfer h e r := by
  obtain ⟨O,base,out,small⟩ := branch.2.2.2.1
  obtain ⟨c⟩ := Fast.jerk_chart O (((X h)⁻¹)^2*δ (δ (k h))/k h)
  have jet : CurvJet h c.w 2 (residue O c.T) := by
    refine ⟨c.T,?_,rfl⟩
    rw [c.scaled]
    change _ = ((X h)⁻¹)^2 * (c.w:K)^1 * δ (δ (k h)) / k h
    ring
  have chart : residue O c.w = 1 ∨ residue O c.w = 0 ∧ residue O c.T = 1 := by
    rcases c.chart with eq|⟨z,t⟩
    · exact .inl (by rw [eq,map_one])
    · exact .inr ⟨z,by rw [t,map_one]⟩
  exact ⟨O,c.w,_,base,out,small,c.ne,jet,chart,shear_second h branch base out,
    speed_failure h branch base out small c.w _ jet chart⟩

end QSR.Integration.Ord.AxisField.Lower
