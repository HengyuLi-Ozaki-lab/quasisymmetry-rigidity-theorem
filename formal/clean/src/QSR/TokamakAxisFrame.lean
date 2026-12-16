import QSR.TokamakCenter
import QSR.TokamakAxisShear

/-! Transport of the actual magnetic label frame between two points of the
original round axis under an oriented rigid rotation about its normal. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.Rotation Matrix Set
open scoped ContDiff

/-- The magnetic tangent and the gradients of both physical labels are carried
by the same ambient rotation between any two points of a circular critical axis.
Only the original smooth equilibrium and strong quasisymmetry are assumed. -/
theorem strongQS_circle_axis_frame_transport {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a c : V} {r : ℝ} (an : a ≠ 0) (rp : 0 < r)
    (circle : ∀ z : V, (z ∈ closure Ω ∧ grad ψ z = 0) ↔
      a ⬝ᵥ (z-c) = 0 ∧ (z-c) ⬝ᵥ (z-c) = r)
    {x y : V} (hx : x ∈ closure Ω) (cx : grad ψ x = 0)
    (hy : y ∈ closure Ω) (cy : grad ψ y = 0)
    (U : V ≃L[ℝ] V) (metric : ∀ b d, U b ⬝ᵥ U d = b ⬝ᵥ d)
    (orientation : ∀ b d, U (b ×₃ d) = U b ×₃ U d)
    (normal : U a = a) (radius : U (x-c) = y-c) :
    U (B x) = B y ∧ U (grad (strength B) x) = grad (strength B) y ∧
      U (grad (alongB B) x) = grad (alongB B) y := by
  obtain ⟨l,_,turn⟩ := strongQS_circle_axis_generator_rotation ho he hq an rp circle
  obtain ⟨q,_,qn,_,geo⟩ := strongQS_axis_geometry ho he hq
  let α := q⁻¹*l
  have tangent (z : V) (hz : z ∈ closure Ω) (cz : grad ψ z = 0) : B z = α • K a c z := by
    have h := congrArg (fun v : V => q⁻¹ • v)
      (((geo z hz cz).1).symm.trans (turn z hz cz))
    simpa only [smul_smul, inv_mul_cancel₀ qn, one_smul] using h
  have kb : U (K a c x) = K a c y := by simp only [K,orientation,normal,radius]
  have ub : U (B x) = B y := by
    rw [tangent x hx cx,tangent y hy cy,U.map_smul,kb]
  obtain ⟨γ,curve,hin,crit,definite⟩ := hq.flux.axis
  have mem s := subset_closure (hin (mem_range_self s))
  have zero s := (crit _ (mem s)).mpr (mem_range_self s)
  let F := fun z : V => B z - α • K a c z
  have dk (z : V) : HasFDerivAt (K a c) (crossCLM a) z :=
    (crossCLM a).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
  have dF (s : ℝ) : HasFDerivAt F (fderiv ℝ B (γ s) - α • crossCLM a) (γ s) :=
    ((smoothAt_of_near he.smoothB (mem s)).differentiableAt (by simp)).hasFDerivAt.sub
      ((dk (γ s)).const_smul α)
  have van (s : ℝ) : F (γ s) = 0 := sub_eq_zero.mpr (tangent _ (mem s) (zero s))
  have der := (axis_field_trace_const_iff curve
    (flux_axis_tangency ho he hq.flux curve hin zero definite) (fun s => he.nonzero _ (mem s))
    (fun s => (dF s).differentiableAt)).mp (fun s => (van s).trans (van 0).symm)
  have strengthNormal (z : V) (hz : z ∈ closure Ω) (cz : grad ψ z = 0) :
      grad (strength B) z = (2:ℝ) • (α • (a ×₃ B z)) := by
    obtain ⟨s,rfl⟩ := (crit z hz).mp cz
    have dz := der s
    rw [(dF s).fderiv] at dz
    change fderiv ℝ B (γ s) (B (γ s)) - α • (a ×₃ B (γ s)) = 0 at dz
    rw [axis_acceleration ho he hq.flux (hin (mem_range_self s)) cz] at dz
    have eq := congrArg (fun v : V => (2:ℝ) • v) (sub_eq_zero.mp dz)
    simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using eq
  have ug : U (grad (strength B) x) = grad (strength B) y := by
    rw [strengthNormal x hx cx,strengthNormal y hy cy,U.map_smul,U.map_smul,orientation,normal,ub]
  let H := grad (strength B)
  let J := grad (alongB B)
  obtain ⟨h,D,_,_,hp,dn,_,ric⟩ := strongQS_axis_shear_riccati ho he hq
  obtain ⟨k,S,kp,uniform⟩ := strongQS_circle_axis_uniform_curvature_shear ho he hq ⟨a,c,r,an,rp,circle⟩
  have mixed (z : V) (hz : z ∈ closure Ω) (cz : grad ψ z = 0) :
      H z ⬝ᵥ J z = -(S*(k^2*D))/Real.sqrt h := by
    have value := (uniform z hz cz).2.1
    change -(cartLength (B z) * (H z ⬝ᵥ J z)) /
      ((cartLength (grad (strength B) z) / (2 * strength B z))^2 * delta B z) = S at value
    rw [(uniform z hz cz).1,(ric z hz cz).2.1,
      show cartLength (B z) = Real.sqrt h from congrArg Real.sqrt (ric z hz cz).1] at value
    have val := (div_eq_iff (mul_ne_zero (pow_ne_zero 2 kp.ne') dn)).mp value
    apply (eq_div_iff (Real.sqrt_pos.mpr hp).ne').mpr
    linarith only [val]
  have axial (z : V) (hz : z ∈ closure Ω) (cz : grad ψ z = 0) : B z ⬝ᵥ J z = 0 := by
    change B z ⬝ᵥ grad (alongB B) z = 0
    rw [eval_grad]
    exact ((strongQS_intrinsic_axis ho he hq hz).mp cz).2.2
  have triple (b d e : V) : (b ×₃ d) ⬝ᵥ e = b ⬝ᵥ (d ×₃ e) :=
    (dotProduct_comm _ _).trans (triple_product_permutation e b d)
  have tripleValue (z : V) (hz : z ∈ closure Ω) (cz : grad ψ z = 0) :
      (B z ×₃ H z) ⬝ᵥ J z = D := (triple ..).trans (ric z hz cz).2.1
  let N := B y ×₃ H y
  have nn : N ≠ 0 := by
    intro bad
    have val := tripleValue y hy cy
    change N ⬝ᵥ J y = D at val
    rw [bad,zero_dotProduct] at val
    exact dn val.symm
  have basis : B y ⬝ᵥ (H y ×₃ N) ≠ 0 :=
    (triple (B y) (H y) N).symm.trans_ne (dotProduct_self_eq_zero.not.mpr nn)
  have movedN : U (B x ×₃ H x) = N := by rw [orientation,ub,show U (H x) = H y from ug]
  refine ⟨ub,ug,sub_eq_zero.mp (separates basis ?_ ?_ ?_)⟩
  · rw [dotProduct_sub,← ub,metric,axial x hx cx,ub,axial y hy cy,sub_self]
  · change H y ⬝ᵥ (U (J x) - J y) = 0
    rw [dotProduct_sub,← show U (H x) = H y from ug,metric,mixed x hx cx,
      show U (H x) = H y from ug,mixed y hy cy,sub_self]
  · change N ⬝ᵥ (U (J x) - J y) = 0
    rw [dotProduct_sub,← movedN,metric,tripleValue x hx cx,movedN]
    exact sub_eq_zero.mpr (tripleValue y hy cy).symm

#print axioms strongQS_circle_axis_frame_transport
end QSR.Target
