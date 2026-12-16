import Grade52

/-! Two evaluations of the same symbols. The first sets only the two
second derivatives to zero and uses the smaller coefficient ring. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m)

noncomputable def speedPoly : Subring K :=
  Subring.closure ((speedBase h : Set K) ∪ {accel h})

theorem speed_poly_le : speedPoly h ≤ speedRing h := by
  apply Subring.closure_le.mpr
  intro z hz
  apply Subring.subset_closure
  rcases hz with l|r
  · exact Or.inl l
  · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp r))

theorem observed_shear (branch : VelocityThree h) :
    (X h)⁻¹ * δ (δ (j h)) ∈ speedBase h := by
  have base (z : K) (hz : z ∈ Coefficients h) : z ∈ speedBase h :=
    Subring.subset_closure (Set.mem_union_left _ hz)
  have ht : (X h)⁻¹ ∈ speedBase h := Subring.subset_closure
    (Set.mem_union_right _ (Set.mem_singleton _))
  have nz : X h ≠ 0 := fun eq => branch.2.1 (eq.symm ▸ isAlgebraic_zero)
  obtain ⟨a,b,ha,hb,eq⟩ := (velocity_bounds h branch).2.1
  rw [eq,mul_add,mul_left_comm (X h)⁻¹ b,inv_mul_cancel₀ nz,mul_one]
  exact add_mem (mul_mem ht (base _ ha)) (base _ hb)

theorem actual_grade (branch : VelocityThree h) :
    GradeSeed h (speedBase h) (fun s => Lead.zero (low m s.val)) ∧
    GradeSeed h (speedPoly h) (fun s => low m s.val) := by
  obtain ⟨c,g,d,f,i,y⟩ := coordinates h
  obtain ⟨kc,wc,_,dj,_⟩ := coeff_coords h
  have jc := (shear_first h kc wc).1
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nz : X h ≠ 0 := fun eq => branch.2.1 (eq.symm ▸ isAlgebraic_zero)
  have base (v : K) (hv : v ∈ Coefficients h) : v ∈ speedBase h :=
    Subring.subset_closure (Set.mem_union_left _ hv)
  have ht : (X h)⁻¹ ∈ speedBase h := Subring.subset_closure
    (Set.mem_union_right _ (Set.mem_singleton _))
  have up : speedBase h ≤ speedPoly h := fun _ hv =>
    Subring.subset_closure (Set.mem_union_left _ hv)
  have dk : ((X h)⁻¹)^1*δ (k h) ∈ speedBase h := by
    have eq : δ (k h) = k h * X h := (mul_div_cancel₀ _ nk).symm
    rw [pow_one,eq,mul_left_comm,inv_mul_cancel₀ nz,mul_one]
    exact base _ kc
  have jd : ((X h)⁻¹)^1*δ (j h) ∈ speedBase h := by
    rw [pow_one]
    exact mul_mem ht (base _ dj)
  have j2 : ((X h)⁻¹)^2*δ (δ (j h)) ∈ speedBase h := by
    rw [pow_two,mul_assoc]
    exact mul_mem ht (observed_shear h branch)
  have r : accel h ∈ speedPoly h := Subring.subset_closure
    (Set.mem_union_right _ (Set.mem_singleton _))
  have k2 : ((X h)⁻¹)^2*δ (δ (k h)) ∈ speedPoly h := by
    have p := mul_mem r (up (base _ kc))
    change ((X h)⁻¹^2*1^1*δ (δ (k h)) / k h)*k h ∈ speedPoly h at p
    rwa [div_mul_cancel₀ _ nk,one_pow,mul_one] at p
  have kp : ∀ s : m.interval, Lead.k (low m s.val) ≠ 0 :=
    fun s => (Pivot.positive h s.val).ne'
  have inv := (realBridge h).div (realBridge h).one c kp
  simp only [one_div] at inv
  have ck : ((X h)⁻¹)^0*k h ∈ speedBase h := by simpa using base _ kc
  have cj : ((X h)⁻¹)^0*j h ∈ speedBase h := by simpa using base _ jc
  have ci : ((X h)⁻¹)^0*(k h)⁻¹ ∈ speedBase h := by simpa using base _ (inv_mem kc)
  have zz : ((X h)⁻¹)^2*0 ∈ speedBase h := by rw [mul_zero];exact (speedBase h).zero_mem
  exact ⟨⟨base,ht,⟨_,c,ck⟩,⟨_,g,cj⟩,⟨_,d,dk⟩,⟨_,f,jd⟩,
    ⟨_,(realBridge h).zero,zz⟩,⟨_,(realBridge h).zero,zz⟩,kp,⟨_,inv,ci⟩⟩,
    ⟨fun z hz => up (base z hz),up ht,⟨_,c,up ck⟩,⟨_,g,up cj⟩,⟨_,d,up dk⟩,⟨_,f,up jd⟩,
      ⟨_,i,k2⟩,⟨_,y,up j2⟩,kp,⟨_,inv,up ci⟩⟩⟩

end QSR.Integration.Ord.AxisField.Lower
