import RingLaw52

/-! Stability of E[t,R,(1-Wt)⁻¹] for the actual coefficient field.
Here t=1/X and the scaled derivative is tδ. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem speed_base_rate (h : Ready u m) (branch : VelocityThree h) (nz : X h ≠ 0) :
    ∀ z ∈ speedBase h, (X h)⁻¹ * δ z ∈ speedRing h := by
  have sub : speedBase h ≤ speedRing h := fun _ hx => Subring.subset_closure (Or.inl hx)
  have mt : (X h)⁻¹ ∈ speedRing h :=
    sub (Subring.subset_closure (Or.inr rfl))
  refine scale_closure (d:=δ) (t:=(X h)⁻¹) (S:=((Coefficients h : Set K) ∪ {(X h)⁻¹})) sub ?_
  rintro _ (hz|rfl)
  · obtain ⟨a,b,ha,hb,eq⟩ := (velocity_bounds h branch).1 _ hz
    rw [eq,mul_add,mul_comm b,← mul_assoc (X h)⁻¹ (X h),inv_mul_cancel₀ nz,one_mul]
    exact add_mem (mul_mem mt (sub (Subring.subset_closure (Or.inl ha))))
      (sub (Subring.subset_closure (Or.inl hb)))
  · rw [speed_parameter h nz]
    exact mul_mem mt (sub_mem (one_mem _) (Subring.subset_closure (Or.inr (.inl rfl))))

theorem stable_speed (h : Ready u m) (branch : VelocityThree h) {O : ValuationSubring K}
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    (hr : accel h ∈ O) (inputs : RateInputs h) : StableSpeed h O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let t := (X h)⁻¹
  let A := speedRing h
  let b := 1 - W h*t
  let a := algebraMap ℂ K (m.a:ℂ)
  have nz : X h ≠ 0 := by rintro e; exact out (e.symm ▸ O.zero_mem)
  have an : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have wm : W h ∈ Coefficients h := (coeff_coords h).2.1
  have red : Reduces O b 1 := by
    have wd := Reduces.self (⟨W h,base _ wm⟩ : O)
    have v := (Reduces.one O).sub (wd.mul small)
    rw [mul_zero,sub_zero] at v
    exact v
  have bn : b ≠ 0 := red.nonzero one_ne_zero
  have low : speedBase h ≤ O.toSubring := by
    apply Subring.closure_le.mpr
    rintro z (hz|rfl)
    · exact base z hz
    · obtain ⟨s,hs,_⟩ := small
      exact hs ▸ s.property
  have up : A ≤ O.toSubring := by
    apply Subring.closure_le.mpr
    rintro z (hz|rfl|rfl)
    · exact low hz
    · exact hr
    · obtain ⟨s,hs,_⟩ := red.inv one_ne_zero
      exact hs ▸ s.property
  have sub : speedBase h ≤ A := fun _ hx => Subring.subset_closure (Or.inl hx)
  have E {z : K} (hm : z ∈ Coefficients h) : z ∈ speedBase h :=
    Subring.subset_closure (Or.inl hm)
  have tm : t ∈ speedBase h := Subring.subset_closure (Or.inr rfl)
  have bm : b ∈ speedBase h := sub_mem (one_mem _) (mul_mem (E wm) tm)
  have im : b⁻¹ ∈ A := Subring.subset_closure (Or.inr (Or.inr rfl))
  have rm : accel h ∈ A := Subring.subset_closure (Or.inr (Or.inl rfl))
  have dt : δ t ∈ A := by
    rw [show δ t = 1 - accel h from speed_parameter h nz]
    exact sub_mem (one_mem _) rm
  have lowRate : ∀ z ∈ speedBase h, t*δ z ∈ A := speed_base_rate h branch nz
  have rate : t*δ (accel h) ∈ A := by
    have hz : (8:K) ∈ Coefficients h := natCast_mem (Coefficients h) 8
    have cq : 8/a ∈ Coefficients h := div_mem hz ((Coefficients h).algebraMap_mem _)
    have cm : 8/a*b ∈ speedBase h := mul_mem (E cq) bm
    have ci : (8/a*b)⁻¹ ∈ A := by
      rw [mul_inv]
      exact mul_mem (sub (E (inv_mem cq))) im
    obtain ⟨x,y,q,ode,qm,ym,rel⟩ := inputs
    exact recover_rate ode rel dt ym (sub qm) (lowRate q qm) (sub cm)
      (lowRate _ cm) rm ci (mul_ne_zero (div_ne_zero (by norm_num) an) bn)
  refine ⟨A,fun _ hz => sub (E hz),fun _ hz => up hz,sub tm,rm,?_⟩
  refine scale_closure (d:=δ) (t:=t) (S:=((speedBase h : Set K) ∪ {accel h,b⁻¹})) le_rfl ?_
  rintro z (hz|rfl|rfl)
  · exact lowRate z hz
  · exact rate
  · exact scale_inv im (lowRate _ bm)

end QSR.Integration.Ord.AxisField.Lower
