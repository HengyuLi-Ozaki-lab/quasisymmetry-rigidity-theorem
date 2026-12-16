import RateDefs21
import LieBase21

/-! Transport of the genuine total-pressure coefficients. All calculations
are for the original ψ, without replacing u by a field of fixed period.
The only scalar inverted in the transport argument is j = N(T). -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.GradedFront
open QSR.TokamakMeridionalObstruction QSR.FrontCramer QSR.FrontCramer.Turn
open Set Filter
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private act_smooth from QSR.Release2.a3_turn.turn_intrinsic
open private generator_total from QSR.TransverseFlux
open private grad_smooth from QSR.RankNecessity

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x : V}

theorem g_smooth (he : Equilibrium Ω B p) (ix : x ∈ Ω) :
    ContDiffAt ℝ ∞ (g B p) x :=
  act_smooth (smoothAt_of_near he.smoothB (subset_closure ix)) (total_smooth he ix)

theorem j_smooth (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) : ContDiffAt ℝ ∞ (j B p ψ) x :=
  act_smooth (frame_smooth he hq ix reg).2 (total_smooth he ix)

theorem e_smooth (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) : ContDiffAt ℝ ∞ (e u ψ) x := by
  have sN := (frame_smooth he hq ix reg).2
  have su := smoothAt_of_near hq.smoothU (subset_closure ix)
  exact (dualB_smooth hq ix reg).clm_apply
    (((sN.fderiv_right (m:=∞) (by simp)).clm_apply su).sub
      ((su.fderiv_right (m:=∞) (by simp)).clm_apply sN))

theorem D_smooth (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) :
    ContDiffAt ℝ ∞ (D B p ψ) x :=
  (g_smooth he ix).div (j_smooth he hq ix reg) nz

private theorem smooth_rot (a o : V) : ContDiff ℝ ∞ (K a o) :=
  (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)

theorem k_smooth (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (a o : V) :
    ContDiffAt ℝ ∞ (k u ψ a o) x :=
  (dualB_smooth hq ix reg).clm_apply (smooth_rot a o).contDiffAt

theorem δ_smooth (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (a o : V) :
    ContDiffAt ℝ ∞ (δ ψ a o) x :=
  act_smooth (smooth_rot a o).contDiffAt (smoothAt_of_near hq.flux.smoothFlux (subset_closure ix))

theorem n_smooth (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) :
    ContDiffAt ℝ ∞ (n B u p ψ a o) x :=
  (D_smooth he hq ix reg nz).mul (k_smooth hq ix reg a o)

theorem delta_n (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) :
    δ ψ a o x + n B u p ψ a o x = S B p ψ a o x := by
  have unit : signedD ψ 1 x (fluxNormal ψ x) = 1 := by
    rw [signedD,one_smul]
    exact first_normal_flux reg
  obtain ⟨hn,hb,hv⟩ := dualB_data hq ix reg
  have out := delta_plus_Dk ho he hq ix unit hn hb hv nz a o
  rw [one_mul] at out
  exact out

theorem delta_n_near (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) :
    (fun y => δ ψ a o y + n B u p ψ a o y) =ᶠ[𝓝 x] S B p ψ a o := by
  have gr := (grad_smooth (smoothAt_of_near hq.flux.smoothFlux (subset_closure ix))).continuousAt
  filter_upwards [ho.isOpen.mem_nhds ix,gr.eventually_ne reg,
      (j_smooth he hq ix reg).continuousAt.eventually_ne nz] with y iy ry ny
  exact delta_n ho he hq iy ry ny a o

theorem S_smooth (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) (a o : V) :
    ContDiffAt ℝ ∞ (S B p ψ a o) x :=
  ((δ_smooth hq ix a o).add (n_smooth he hq ix reg nz a o)).congr_of_eventuallyEq
    (delta_n_near ho he hq ix reg nz a o).symm

theorem dT (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    fderiv ℝ (totalPressure p B) x =
      j B p ψ x • fderiv ℝ ψ x + g B p x • dualB u ψ x := by
  have unit : signedD ψ 1 x (fluxNormal ψ x) = 1 := by
    rw [signedD,one_smul]
    exact first_normal_flux reg
  obtain ⟨hn,hb,hv⟩ := dualB_data hq ix reg
  have out := total_split ho he hq ix unit hn hb hv
  rw [signedD,one_smul] at out
  exact out

theorem act_T (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) {Y : Target.Field} (hy : DifferentiableAt ℝ Y x) :
    act u (act Y (totalPressure p B)) x =
      act (RotationVariation.variation u Y) (totalPressure p B) x := by
  have su := (smoothAt_of_near hq.smoothU (subset_closure ix)).differentiableAt (by simp)
  have vanish : act u (totalPressure p B) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.isOpen.mem_nhds ix] with y iy using generator_total ho he hq iy
  have z : act Y (act u (totalPressure p B)) x = 0 := by
    rw [act,vanish.fderiv_eq,fderiv_const]; rfl
  rw [RotationVariation.commutator su hy ((total_smooth he ix).of_le (by decide)),z,add_zero]

theorem ug (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) : act u (g B p) x = 0 := by
  have sb := (smoothAt_of_near he.smoothB (subset_closure ix)).differentiableAt (by simp)
  have z : RotationVariation.variation u B x = 0 := (interior_identities ho he hq ix).2.1
  rw [g,act_T ho he hq ix sb,act,z,map_zero]

theorem uN_tangent (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    fderiv ℝ ψ x (RotationVariation.variation u (fluxNormal ψ) x) = 0 := by
  have su := (smoothAt_of_near hq.smoothU (subset_closure ix)).differentiableAt (by simp)
  have sN := (frame_smooth he hq ix reg).2.differentiableAt (by simp)
  have sp := smoothAt_of_near hq.flux.smoothFlux (subset_closure ix)
  have ux : act u ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.isOpen.mem_nhds ix] with y iy using (interior_identities ho he hq iy).1
  have nx : act (fluxNormal ψ) ψ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(grad_smooth sp).continuousAt.eventually_ne reg] with y ry using
      first_normal_flux ry
  have z : act u (act (fluxNormal ψ) ψ) x = 0 := by
    rw [act,nx.fderiv_eq,fderiv_const]; rfl
  have z' : act (fluxNormal ψ) (act u ψ) x = 0 := by
    rw [act,ux.fderiv_eq,fderiv_const]; rfl
  exact (by rw [RotationVariation.commutator su sN (sp.of_le (by decide)),z',add_zero] at z; exact z)

theorem uj (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    act u (j B p ψ) x = e u ψ x * g B p x := by
  have sN := (frame_smooth he hq ix reg).2.differentiableAt (by simp)
  rw [j,act_T ho he hq ix sN,act,dT ho he hq ix reg,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    uN_tangent ho he hq ix reg,smul_zero,zero_add,smul_eq_mul,mul_comm]
  rfl

theorem uD (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ix : x ∈ Ω) (reg : grad ψ x ≠ 0) (nz : j B p ψ x ≠ 0) :
    act u (D B p ψ) x = -e u ψ x * D B p ψ x ^ 2 := by
  have sd := (D_smooth he hq ix reg nz).differentiableAt (by simp)
  have sj := j_smooth he hq ix reg
  have eq : (fun y => D B p ψ y * j B p ψ y) =ᶠ[𝓝 x] g B p :=
    (sj.continuousAt.eventually_ne nz).mono fun y hy => div_mul_cancel₀ _ hy
  have h := DFunLike.congr_fun (eq.fderiv_eq (𝕜:=ℝ)) (u x)
  rw [fderiv_mul sd (sj.differentiableAt (by simp))] at h
  change D B p ψ x * act u (j B p ψ) x + j B p ψ x * act u (D B p ψ) x =
    act u (g B p) x at h
  rw [ug ho he hq ix,uj ho he hq ix reg,← eq.self_of_nhds] at h
  apply mul_left_cancel₀ nz
  linear_combination h

end QSR.DC.Rate
