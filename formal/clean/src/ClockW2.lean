import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

private theorem tangentW2 (ctrl : Controlled67 h O) (nx : X h ≠ 0)
    (tiny : Reduces O (X h)⁻¹ 0) (du : (X h)⁻¹ * δ (U h) ∈ O) :
    Tangent69 h O (X h)⁻¹ := by
  have unit := inv_mul_cancel₀ nx
  have x : (X h)⁻¹ * X h ∈ O := by rw [unit]; exact O.one_mem
  have log := ctrl _ (as_member tiny) x du
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mem := inv_mem (lo (first_coords h).2.2.2)
  refine ⟨inv_ne_zero nx,tiny,mem,x,du,.inl ⟨rfl,unit⟩,log,?_,fun _ p => small_der67 log p,
    fun _ p => iterate69 (intrinsic_stable h) log p,iterate69 (intrinsic_stable h) log mem⟩
  intro z p hm
  by_cases nz : z = 0
  · rw [nz,map_zero,mul_zero]; exact O.zero_mem
  have q := O.toSubring.mul_mem (log z p) hm
  rwa [div_mul_cancel₀ _ nz] at q

/-- The inverse logarithmic curvature speed is a valid clock at the unit end.
Both ratios of time scales are units. -/
theorem clockW2 (ctrl : Controlled67 h O) (tan : Tangent69 h O η)
    (nx : X h ≠ 0) (bnd : (k h)^2/X h ∈ O)
    (bd : η/(k h)⁻¹^2 ∈ O) (ns : ¬ Reduces O (η/(k h)⁻¹^2) 0)
    {y : ResidueField O} (ny : y ≠ 0) (hy : Reduces O (η*δ (U h)) y) :
    let ρ := (X h)⁻¹
    Tangent69 h O ρ ∧ ∃ t s : ResidueField O, t ≠ 0 ∧ s ≠ 0 ∧
      Reduces O (ρ*(k h)^2) t ∧ Reduces O (ρ*δ (U h)) s := by
  intro ρ
  obtain ⟨t,ht⟩ := (show ∃ t, Reduces O (ρ*(k h)^2) t from
    ⟨_,Reduces.self (⟨_,by rw [mul_comm,← div_eq_mul_inv]; exact bnd⟩ : O)⟩)
  obtain ⟨u,hu⟩ := (show ∃ u, Reduces O (η/(k h)⁻¹^2) u from ⟨_,Reduces.self (⟨_,bd⟩ : O)⟩)
  rw [inv_pow,div_inv_eq_mul] at hu
  have nu : u ≠ 0 := by
    intro e
    apply ns
    rw [inv_pow,div_inv_eq_mul,← e]
    exact hu
  have nt : t ≠ 0 := by
    intro e
    have val : Reduces O (η*X h) _ := Reduces.self (⟨_,tan.x⟩ : O)
    have q := val.mul ht
    rw [e,mul_zero,← mul_assoc,mul_assoc η,show X h*ρ=1 from mul_inv_cancel₀ nx,
      mul_one] at q
    exact nu (hu.unique q)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have rate := ht.div hu nu
  rw [mul_div_mul_right _ _ (pow_ne_zero 2 nk)] at rate
  have d := rate.mul hy
  rw [← mul_assoc,div_mul_cancel₀ _ tan.ne] at d
  have tiny := rate.mul tan.tiny
  rw [div_mul_cancel₀ _ tan.ne,mul_zero] at tiny
  exact ⟨tangentW2 h ctrl nx tiny (as_member d),t,_,nt,mul_ne_zero (div_ne_zero nt nu) ny,ht,d⟩

end QSR.Integration.Ord.AxisField.Lower

