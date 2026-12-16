import QSR.AxisIntrinsic

/-! Classify an actual Killing witness and restrict it to the intrinsic axis. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.Rotation QSR.VacuumRank QSR.FluxTransport Set Filter Matrix
open scoped ContDiff Topology

private theorem split_jet (D : Jet) (v : V) :
    v ᵥ* D = ((2:ℝ)⁻¹ • curl D) ×₃ v + (strain D) *ᵥ v := by
  funext i
  fin_cases i <;> simp [curl, strain, cross_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three] <;> ring

/-- A smooth Cartesian Killing field on the original connected domain has
one affine formula that also holds on its entire boundary. -/
theorem killing_affine_on_closure {Ω : Set V} {U : Field} (hΩ : Domain Ω)
    (hs : SmoothNear (closure Ω) U) (hK : Killing Ω U) :
    ∃ a d : V, ∀ x ∈ closure Ω, U x = a ×₃ x + d := by
  obtain ⟨o, ho⟩ := hΩ.isConnected.nonempty
  let a := (2:ℝ)⁻¹ • curl (fieldJet U o)
  let A := crossCLM a
  let F : Field := fun x => U x - A x
  have du (x : V) (hx : x ∈ Ω) : fderiv ℝ U x = A := by
    ext1 v
    rw [← eval_fieldJet, split_jet, hK x (subset_closure hx),
      killing_curl_eq hΩ hs hK hx ho, Matrix.zero_mulVec, add_zero]
    rfl
  have df (x : V) (hx : x ∈ Ω) : HasFDerivAt F (0 : V →L[ℝ] V) x := by
    have hu := (smoothAt_of_near hs (subset_closure hx)).differentiableAt (by simp)
    simpa only [F, du x hx, sub_self] using hu.hasFDerivAt.sub A.hasFDerivAt
  have identity (x : V) (hx : x ∈ Ω) : U x = a ×₃ x + F o := by
    have eqn := hΩ.isOpen.is_const_of_fderiv_eq_zero hΩ.isConnected.isPreconnected
      (fun y hy => (df y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (df y hy).fderiv) hx ho
    exact sub_eq_iff_eq_add.mp eqn |>.trans (add_comm _ _)
  refine ⟨a,F o,fun x hx => ?_⟩
  exact tendsto_nhds_unique_of_frequently_eq (smoothAt_of_near hs hx).continuousAt
    (A.continuous.continuousAt.add continuousAt_const)
    ((mem_closure_iff_frequently.mp hx).mono fun y hy => identity y hy)

/-- Every Killing witness of the original quantified statement is a pure
rotation about one affine line, with nonzero angular vector. -/
theorem killing_strongQS_rotation {Ω : Set V} {B U : Field} {p χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p χ U) (hK : Killing Ω U) :
    ∃ a o : V, a ≠ 0 ∧ ∀ x ∈ closure Ω, U x = K a o x := by
  obtain ⟨a,d,affine⟩ := killing_affine_on_closure hΩ hQ.smoothU hK
  obtain ⟨γ,hγ,hin,critical,hdef⟩ := hQ.flux.axis
  have mem (t : ℝ) := subset_closure (hin (mem_range_self t))
  have hz (t : ℝ) := (critical _ (mem t)).mpr (mem_range_self t)
  obtain ⟨c, _, par, _⟩ := axis_generator_and_strength hΩ hE hQ hγ hin hz hdef
  have van (l : V) (z : ℝ) (constant : ∀ t, l ⬝ᵥ U (γ t) = z) : z = 0 := by
    obtain ⟨t,ht⟩ := axis_height_rolle hγ l
    obtain ⟨r,hr⟩ := flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef t
    simpa [par, hr, ht, dotProduct_smul] using (constant t).symm
  have perp : a ⬝ᵥ d = 0 := van a (a ⬝ᵥ d) fun t => by
    rw [affine _ (mem t), dotProduct_add, dot_self_cross, zero_add]
  have an : a ≠ 0 := by
    rintro rfl
    have dn : d = 0 := dotProduct_self_eq_zero.mp (van d (d ⬝ᵥ d) fun t => by
      simp [affine _ (mem t)])
    obtain ⟨x,hx,hn⟩ := hQ.nontrivial
    exact hn (by simp [affine x hx, dn])
  let o : V := (a ⬝ᵥ a)⁻¹ • (a ×₃ d)
  have double : a ×₃ (a ×₃ d) = (a ⬝ᵥ d) • a - (a ⬝ᵥ a) • d := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have center : a ×₃ o = -d := by
    simp [o, map_smul, double, perp, smul_smul, dotProduct_self_eq_zero.not.mpr an]
  exact ⟨a,o,an,fun x hx => by simp only [affine x hx, K, map_sub, center, sub_neg_eq_add]⟩

/-- Even if the flux and generator are replaced in the conclusion, the
physical field on the original witness's critical circle is a fixed
nonzero angular vector crossed with the position relative to one center. -/
theorem killing_output_axis_velocity {Ω : Set V} {B u v : Field} {p ψ χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    (output : StrongQS Ω B p χ v) (hK : Killing Ω v) :
    ∃ a o : V, a ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → B x = K a o x := by
  obtain ⟨a,o,an,act⟩ := killing_strongQS_rotation hΩ hE output hK
  obtain ⟨c,_,cn,_,geom⟩ := strongQS_axis_geometry hΩ hE output
  refine ⟨c⁻¹ • a, o, smul_ne_zero (inv_ne_zero cn) an, ?_⟩
  intro x hx hz
  have crit := (strongQS_intrinsic_axis hΩ hE output hx).mpr
    ((strongQS_intrinsic_axis hΩ hE input hx).mp hz)
  have eqn := (geom x hx crit).1.symm.trans (act x hx)
  simpa [K, smul_smul, cn, LinearMap.map_smul₂] using congrArg (fun y : V => c⁻¹ • y) eqn

/-- The uniquely normalized infinitesimal Euclidean rotation reconstructed
from the physical field and its first derivative at the marked point. -/
def physicalAxisRotation (B : Field) (x y : V) : V :=
  let b := B x
  let w := fderiv ℝ B x b
  b + ((1 / (b ⬝ᵥ b)) • (b ×₃ w)) ×₃ (y - x)

/-- A single nonzero factor works for the whole closed domain and every
possible marked point of the original input's critical circle. -/
theorem killing_output_reconstructed {Ω : Set V} {B u v : Field} {p ψ χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    (output : StrongQS Ω B p χ v) (hK : Killing Ω v) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      ∀ y ∈ closure Ω, v y = c • physicalAxisRotation B x y := by
  obtain ⟨a,o,_,act⟩ := killing_strongQS_rotation hΩ hE output hK
  obtain ⟨c,_,cn,_,geom⟩ := strongQS_axis_geometry hΩ hE output
  refine ⟨c,cn,?_⟩
  intro x hx hz
  have crit := (strongQS_intrinsic_axis hΩ hE output hx).mpr
    ((strongQS_intrinsic_axis hΩ hE input hx).mp hz)
  obtain ⟨γ,_,hin,hcrit,_⟩ := input.flux.axis
  have hm := hin ((hcrit _ hx).mp hz)
  have near : v =ᶠ[𝓝 x] K a o := by
    filter_upwards [hΩ.isOpen.mem_nhds hm] with y hy using act y (subset_closure hy)
  have dact : fderiv ℝ v x = crossCLM a := by
    rw [near.fderiv_eq]
    exact ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  let b := B x
  let w := fderiv ℝ B x b
  have par := (geom x hx crit).1
  have orth : (c⁻¹ • a) ⬝ᵥ b = 0 := by
    have eqn := dot_self_cross a (x-o)
    change a ⬝ᵥ K a o x = 0 at eqn
    rw [← act x hx, par, dotProduct_smul, smul_eq_mul] at eqn
    simp only [smul_dotProduct, smul_eq_mul, b, (mul_eq_zero.mp eqn).resolve_left cn, mul_zero]
  have acc : w = (c⁻¹ • a) ×₃ b := by
    have e := sub_eq_zero.mp (interior_identities hΩ hE output hm).2.1
    rw [par, map_smul, dact] at e
    simpa [w,b,LinearMap.map_smul₂,smul_smul,cn] using congrArg (fun z : V => c⁻¹ • z) e
  have ident := (axis_rotation_reconstruction b w (hE.nonzero _ hx)).2.2.2 _ orth acc
  intro y hy
  change v y = c • (b + ((1 / (b ⬝ᵥ b)) • (b ×₃ w)) ×₃ (y-x))
  rw [ident, smul_add, LinearMap.map_smul₂, smul_smul, mul_inv_cancel₀ cn, one_smul]
  change v y = c • B x + a ×₃ (y-x)
  rw [← par, act y hy, act x hx]
  simp only [K, map_sub]
  abel

#print axioms killing_output_reconstructed
#print axioms killing_affine_on_closure
#print axioms killing_strongQS_rotation
#print axioms killing_output_axis_velocity
end QSR.Target
