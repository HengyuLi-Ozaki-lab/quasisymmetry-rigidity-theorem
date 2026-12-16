import Exclude86
import CheckOther86
import CheckB86
import CheckDB86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ σ : K} {n j : ℕ}

theorem certificates86 : Tests86 :=
  ⟨support86P0,support86P1,support86P2,support86P3,support86H0,support86H1,support86H2,
    support86G0,support86G1,support86B0,support86B1⟩

theorem finite_speed86 (rows : FieldRows h r)
    (co : ConstantsIn O) {w v : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (nx : X h ≠ 0) (vel : Speed83 h O η τ) :
    ¬ Reduces O (τ/eps83 h) 0 :=
  no_infinity86 h r rows certificates86 co st hw hu g nx vel

theorem finite_bounds86 (rows : FieldRows h r)
    (co : ConstantsIn O) {w v : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (nx : X h ≠ 0) (vel : Speed83 h O η τ) :
    Speed83 h O η (eps83 h) ∧ Reduces O (vt83 h 0) 0 ∧
      ∀ i, i≤5 → PairBound84 h O (eps83 h) i := by
  have not_sm := finite_speed86 h r rows co st hw hu g nx vel
  obtain ⟨y,red⟩ := (show ∃ y, Reduces O (τ/eps83 h) y from ⟨_,Reduces.self (⟨_,vel.rate⟩ : O)⟩)
  have ny : y ≠ 0 := by rintro rfl;exact not_sm red
  have inv := red.inv ny
  rw [inv_div] at inv
  have conv (z : K) (mem : τ*z ∈ O) : eps83 h*z ∈ O := by
    have q := O.toSubring.mul_mem (as_member inv) mem
    rwa [← mul_assoc,div_mul_cancel₀ _ vel.tn] at q
  have s : Speed83 h O η (eps83 h) := by
    refine ⟨vel.en,vel.es,vel.bs,vel.en,vel.es,?_,?_,conv _ vel.horizontal,conv _ vel.vertical,
      .inl (div_self vel.en),?_⟩
    · have q := vel.gap.mul red
      rwa [div_mul_div_cancel₀ vel.tn,zero_mul] at q
    · rw [div_self vel.en];exact O.one_mem
    · obtain ⟨z,hz,hp⟩ := vel.compare
      have ez := inv.mul hz
      have ep := inv.mul hp
      rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ vel.tn] at ez
      rw [← mul_assoc,div_mul_cancel₀ _ vel.tn,← mul_assoc] at ep
      exact ⟨_,ez,ep⟩
  exact ⟨s,bounded84 h r rows co st nx g (as_member hw) (as_member hu) s⟩

theorem measured_finite86 (rows : FieldRows h r) (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 3 ∧
      Speed83 h O η (eps83 h) ∧ Reduces O (vt83 h 0) 0 ∧
      ∀ i, i≤5 → PairBound84 h O (eps83 h) i := by
  obtain ⟨O,co,w,v,η,τ,st,hw,hu,ind,g,vert,nx,sm,fast,s⟩ := measured_scale83 h sel
  exact ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,finite_bounds86 h r rows co st hw hu g nx s⟩

end QSR.Integration.Ord.AxisField.Lower
