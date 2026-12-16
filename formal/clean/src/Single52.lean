import Rate52
import RingClose52

/-! A normalized velocity pole cannot satisfy even one further quartic
equation. The open transfer asks for this equation at just one pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

def QuarticZero {F : Type} [Field F] (e v : F) : Prop :=
  4*v^4 - 17*e*v^3 + 27*e^2*v^2 + 3*e^3*v - 25*e^4 = 0

theorem measured_regular (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {v : ResidueField O} (jet : CurvJet h (1:O) 2 v) : StableSpeed h O := by
  have hr : accel h ∈ O := by
    obtain ⟨x,hx,_⟩ := jet
    change (x:K) = accel h at hx
    rw [← hx]
    exact x.property
  exact stable_speed h branch base out small hr (measured_rate_inputs h r rows branch)

theorem forbidden_quartic (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {v : ResidueField O} (jet : CurvJet h e 2 v)
    (chart : e = 1 ∨ residue O e = 0 ∧ v = 1) :
    ¬ QuarticZero (residue O e) v := by
  letI : CharZero (ResidueField O) := residue_charZero base
  intro eq
  rcases chart with rfl|⟨zero,unit⟩
  · obtain ⟨i,p,hi,_,a,b⟩ := velocity_pivots h r rows branch base out small jet
    rw [map_one] at eq a b
    have g : RowG 1 v i p 0 0 0 := by
      obtain ⟨ks,ps⟩ := solve_low a b
      unfold RowG
      rw [ks,ps]
      unfold QuarticZero at eq
      linear_combination 3*eq
    have good := measured_regular h r rows branch base out small jet
    have zero := (tangent_failure h base out jet hi a b g).1
    exact no_regular_g h base out small jet hi a b g (stable_data h branch out zero good)
  · norm_num [QuarticZero,zero,unit] at eq

theorem missing_g (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {v : ResidueField O} (jet : CurvJet h e 2 v)
    (chart : e = 1 ∨ residue O e = 0 ∧ v = 1) :
    ∃ i p, CurvJet h e 3 i ∧ CurvJet h e 4 p ∧ Vanish h e 4 ∧
      RowP (residue O e) v i ∧ RowDP (residue O e) v i p ∧
      (¬ QuarticZero (residue O e) v) ∧ ∀ x y z, ¬ RowG (residue O e) v i p x y z := by
  letI : CharZero (ResidueField O) := residue_charZero base
  have bad := forbidden_quartic h r rows branch base out small jet chart
  obtain ⟨i,p,hi,hp,a,b⟩ := velocity_pivots h r rows branch base out small jet
  refine ⟨i,p,hi,hp,?_,a,b,bad,fun _ _ _ g => bad (obstruction_g a b g)⟩
  apply shear_zero h branch base small e 3
  intro n hn le
  interval_cases n
  · exact curv_one h base out e
  · exact curv_mem h base jet
  · exact curv_mem h base hi

def SingleG : Prop :=
  ∃ (O : ValuationSubring K) (e : O) (v : ResidueField O),
    (∀ z ∈ Coefficients h, z ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0 ∧
    CurvJet h e 2 v ∧ (e = 1 ∨ residue O e = 0 ∧ v = 1) ∧
    QuarticZero (residue O e) v

theorem no_velocity_of_single (rows : FieldRows h r) (last : SingleG h) : ¬ VelocityThree h := by
  rintro branch
  obtain ⟨_,_,_,base,out,small,jet,chart,zero⟩ := last
  exact forbidden_quartic h r rows branch base out small jet chart zero

end QSR.Integration.Ord.AxisField.Lower
