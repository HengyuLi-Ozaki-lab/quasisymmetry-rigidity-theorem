import Pole67
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

/-- At the curvature pole regularity of the logarithmic derivative
is used on the physical field, with no derivation on the residue field. -/
noncomputable def y68 := δ (U h)/U h + 2*X h
noncomputable def q68 (_h : Ready u m) := algebraMap ℂ K (m.a:ℂ) * algebraMap ℂ K (m.b:ℂ)

theorem du68 : δ (U h) = U h * (y68 h - 2 * X h) := by
  rw [y68,add_sub_cancel_right]
  by_cases hu : U h = 0
  · rw [hu,Derivation.map_zero,zero_mul]
  exact (mul_div_cancel₀ _ hu).symm

theorem diff_scaled68 (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    {z t : K} (mem : z ∈ intrinsic h) (mx : t*z ∈ O) : t*δ z ∈ O := by
  by_cases nz : z = 0
  · rw [nz,Derivation.map_zero,mul_zero]
    exact O.zero_mem
  have e : t*δ z = t*z*(δ z/z) := by field_simp; ring
  rw [e]
  exact O.toSubring.mul_mem mx (reg _ mem)

theorem regular_iter68 (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    {z : K} (mem : z ∈ intrinsic h) (mz : z ∈ O) (n : ℕ) : δ^[n] z ∈ O := by
  induction n generalizing z with
  | zero => exact mz
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have t := diff_scaled68 h reg mem (t:=1) (by rw [one_mul]; exact mz)
    rw [one_mul] at t
    exact ih (intrinsic_stable h _ mem) t

theorem small_iter68 (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    {z : K} (mem : z ∈ intrinsic h) (mz : Reduces O z 0) (n : ℕ) :
    Reduces O (δ^[n] z) 0 := by
  induction n generalizing z with
  | zero => exact mz
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih (intrinsic_stable h _ mem)
    by_cases nz : z = 0
    · rw [nz,Derivation.map_zero]
      exact Reduces.zero O
    have r := mz.mul (Reduces.self (⟨δ z / z,reg z mem⟩ : O))
    change Reduces O (z*(δ z/z)) (0*_) at r
    rwa [mul_div_cancel₀ _ nz,zero_mul] at r

theorem normalized_k68 (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) (n : ℕ) :
    (k h)⁻¹ * δ^[n] (k h) ∈ O := by
  induction n with
  | zero =>
    change (k h)⁻¹ * k h ∈ O
    rw [inv_mul_cancel₀ (show k h ≠ 0 from inc_ne (curvature_nonzero h))]
    exact O.one_mem
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact diff_scaled68 h reg (seeds δ (k h) (j h) n).1 ih

theorem normalized_j68 (co : ConstantsIn O) (ww : W h ∈ O)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) (n : ℕ) : δ^[n] (j h) ∈ O := by
  have ne : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ia : (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact co _
  apply regular_iter68 h reg (seeds δ (k h) (j h) 0).2 _ n
  have t := O.toSubring.mul_mem ia ww
  rwa [shear h,← mul_assoc,inv_mul_cancel₀ ne,one_mul] at t

theorem regular_xy68 (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) :
    X h ∈ intrinsic h ∧ y68 h ∈ intrinsic h ∧
      ∀ i : ℕ, δ^[i] (X h) ∈ O ∧ δ^[i] (y68 h) ∈ O := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have hk : k h ∈ intrinsic h := l (first_coords h).1
  have hu : U h ∈ intrinsic h := l (first_coords h).2.2.1
  have hx : X h ∈ intrinsic h := l (first_coords h).2.2.2
  have hy : y68 h ∈ intrinsic h :=
    add_mem (div_mem (intrinsic_stable h _ hu) hu) (mul_mem (natCast_mem (intrinsic h) 2) hx)
  have mx : X h ∈ O := reg _ hk
  have my : y68 h ∈ O := O.toSubring.add_mem (reg _ hu)
    (O.toSubring.mul_mem (show (2:K) ∈ O.toSubring from natCast_mem O.toSubring 2) mx)
  exact ⟨hx,hy,fun i => ⟨regular_iter68 h reg hx mx i,regular_iter68 h reg hy my i⟩⟩

noncomputable def error68 := δ (W h) + W h ^ 2 + q68 h + 2 * U h

theorem error_small68 (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O) (i : ℕ) :
    Reduces O (δ^[i] (error68 h)) 0 := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have hw : W h ∈ intrinsic h := l (first_coords h).2.1
  have hu : U h ∈ intrinsic h := l (first_coords h).2.2.1
  have q : q68 h ∈ intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _)
  have e : error68 h ∈ intrinsic h := add_mem
    (add_mem (add_mem (intrinsic_stable h _ hw) (pow_mem hw 2)) q)
    (mul_mem (natCast_mem (intrinsic h) 2) hu)
  apply small_iter68 h reg e _ i
  let a := algebraMap ℂ K (m.a:ℂ)
  let z := algebraMap ℂ K (m.lam:ℂ)
  have eq : error68 h = a*z/k h^2 - a^2/k h^4 := by
    unfold error68 q68
    linear_combination shear_law h
  rw [eq]
  have ra := co.specialize (m.a:ℂ)
  have rz := co.specialize (m.lam:ℂ)
  have r₁ := (ra.mul rz).mul (small.pow 2)
  have r₂ := (ra.pow 2).mul (small.pow 4)
  simpa only [a,z,inv_pow,← div_eq_mul_inv,zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 4 ≠ 0),mul_zero,sub_zero] using r₁.sub r₂

end QSR.Integration.Ord.AxisField.Lower

