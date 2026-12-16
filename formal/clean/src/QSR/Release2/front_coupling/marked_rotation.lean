import QSR.Release2.front_coupling.marked_point
import QSR.TokamakRigidTurn
import QSR.TokamakFrontJets

/-! Transport of pressure/flux marks by the rigid rotation determined on
the open good side of a regular front. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open Set Filter Metric Matrix
open scoped Topology ContDiff
open private rot_deriv from QSR.RotationVariation

def rotate (a o : V) (t : ℝ) (x : V) : V := o+tokamakTurn a t (x-o)

private theorem rotate_zero (a o x : V) : rotate a o 0 x=x := by
  simp [rotate,tokamakTurn_zero]

private theorem rotate_deriv (a o x : V) (t : ℝ) :
    HasDerivAt (fun s => rotate a o s x) (K a o (rotate a o t x)) t := by
  simpa only [rotate,K,add_sub_cancel_left] using (tokamakTurn_path a (x-o) t).const_add o

private theorem rotate_space (a o : V) (t : ℝ) (x : V) :
    HasFDerivAt (rotate a o t) (tokamakTurn a t) x := by
  simpa only [rotate,ContinuousLinearMap.comp_id] using
    (((tokamakTurn a t).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).const_add o)

private def inner (Ω : Set V) (ψ : Scalar) (α ρ : ℝ) : Set V :=
  {x | x∈Ω ∧ 0 < |ψ x-α| ∧ |ψ x-α|<ρ}

private theorem inner_open {Ω : Set V} {B : Field} {p ψ : Scalar} (dom : Domain Ω)
    (flux : Flux Ω B p ψ) (α ρ : ℝ) : IsOpen (inner Ω ψ α ρ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x ⟨hx,hlo,hhi⟩
  have cont := ((smoothAt_of_near flux.smoothFlux (subset_closure hx)).continuousAt.sub
    (continuousAt_const (y:=α))).abs
  filter_upwards [dom.isOpen.mem_nhds hx,cont.eventually (Ioo_mem_nhds hlo hhi)] with y iy hv
  exact ⟨iy,hv.1,hv.2⟩

private theorem inner_orbit {Ω : Set V} {B u : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {a o : V} {α ρ : ℝ}
    (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    (covered : ∀ x∈Ω, |ψ x-α|<ρ → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {x : V} (hx : x∈inner Ω ψ α ρ) (t : ℝ) :
    rotate a o t x∈Ω ∧ ψ (rotate a o t x)=ψ x ∧ B (rotate a o t x)=tokamakTurn a t (B x) ∧
      totalPressure p B (rotate a o t x)=totalPressure p B x := by
  let γ := fun s => rotate a o s x
  let S := {y∈closure Ω | ψ y=ψ x}
  have regular : grad ψ x≠0 := fun z => (sub_ne_zero.mp (abs_pos.mp hx.2.1)) (axisValue x (subset_closure hx.1) z)
  obtain ⟨comp,ins,_⟩ := tokamak_regular_level_geometry dom qs.flux hx.1 regular
  have dg (s : ℝ) : HasDerivAt γ (K a o (γ s)) s := rotate_deriv a o x s
  have cg : Continuous γ := continuous_iff_continuousAt.mpr fun s => (dg s).continuousAt
  have on (s : ℝ) : γ s∈S := by
    let times := γ ⁻¹' S
    have closed : IsClosed times := comp.isClosed.preimage cg
    have opened : IsOpen times := by
      apply isOpen_iff_mem_nhds.mpr
      intro r hr
      have member : γ r ∈ S := hr
      have innerR : γ r∈inner Ω ψ α ρ := ⟨ins member,member.2.symm ▸ hx.2⟩
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((cg.continuousAt (x:=r)).preimage_mem_nhds
        ((inner_open dom qs.flux α ρ).mem_nhds innerR))
      have dz (b : ℝ) (hb : b∈ball r δ) : HasDerivAt (ψ ∘ γ) 0 b := by
        have memberB : γ b∈inner Ω ψ α ρ := hball hb
        have dp := (smoothAt_of_near qs.flux.smoothFlux (subset_closure memberB.1)).differentiableAt (by simp)
        exact (covered _ memberB.1 memberB.2.2).2 ▸ dp.hasFDerivAt.comp_hasDerivAt b (dg b)
      filter_upwards [ball_mem_nhds r hδ] with b hb
      have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f':=fun _ => 0) (fun q hq => (dz q hq).hasDerivWithinAt) (C:=0) (fun _ _ => by simp)
        (mem_ball_self hδ) hb
      have same : ψ (γ b)=ψ (γ r) := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
      exact ⟨subset_closure (hball hb).1,same.trans member.2⟩
    have h0 : (0:ℝ) ∈ times := by
      change rotate a o 0 x∈S
      rw [rotate_zero]
      exact ⟨subset_closure hx.1,rfl⟩
    exact (show s∈times from (IsClopen.eq_univ ⟨closed,opened⟩ ⟨0,h0⟩).symm ▸ mem_univ s)
  have db (s : ℝ) : HasDerivAt (B ∘ γ) (a ×₃ B (γ s)) s := by
    have mem := ins (on s)
    have hb := (smoothAt_of_near eq.smoothB (subset_closure mem)).differentiableAt (by simp)
    have comm := sub_eq_zero.mp (covered (γ s) mem ((on s).2.symm ▸ hx.2.2)).1
    change fderiv ℝ B (γ s) (K a o (γ s))=fderiv ℝ (K a o) (γ s) (B (γ s)) at comm
    rw [(rot_deriv a o (γ s)).fderiv] at comm
    exact comm ▸ hb.hasFDerivAt.comp_hasDerivAt s (dg s)
  have magnetic : B (γ t)=tokamakTurn a t (B x) := by
    simpa only [Function.comp_apply,γ,rotate_zero] using tokamakTurn_of_trajectory convex_univ (mem_univ 0)
      (fun s _ => db s) (mem_univ t)
  obtain ⟨P,press⟩ := qs.flux.pressureProfile
  have value : p (γ t)=p x := by rw [press _ (on t).1,press _ (subset_closure hx.1),(on t).2]
  refine ⟨ins (on t),(on t).2,magnetic,?_⟩
  change 2*p (γ t)+(B (γ t) ⬝ᵥ B (γ t))=2*p x+(B x ⬝ᵥ B x)
  rw [value,magnetic,(tokamakTurn_rigid a t).1]

private theorem grad_rotate {a o x : V} {t : ℝ} {f : Scalar}
    (dy : DifferentiableAt ℝ f (rotate a o t x))
    (same : f ∘ rotate a o t =ᶠ[𝓝 x] f) :
    grad f (rotate a o t x)=tokamakTurn a t (grad f x) := by
  have de := (dy.hasFDerivAt.comp x (rotate_space a o t x)).congr_of_eventuallyEq same.symm
  have idn := de.fderiv
  let diff := grad f (rotate a o t x)-tokamakTurn a t (grad f x)
  obtain ⟨w,hw⟩ := (tokamakTurnEquiv a t).surjective diff
  change tokamakTurn a t w=diff at hw
  have act := DFunLike.congr_fun idn w
  change fderiv ℝ f x w=fderiv ℝ f (rotate a o t x) (tokamakTurn a t w) at act
  rw [←eval_grad,←eval_grad] at act
  have orth : diff ⬝ᵥ diff=0 := by
    calc
      diff ⬝ᵥ diff = tokamakTurn a t w ⬝ᵥ (grad f (rotate a o t x)-tokamakTurn a t (grad f x)) := by rw [hw]
      _ = 0 := by rw [dotProduct_sub,(tokamakTurn_rigid a t).1,act,sub_self]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp orth)

/-- First jets of genuine flux and total pressure, and actual magnetic field,
transform on the whole stopping-level rotation group, from the two original
zero defects on strictly inner levels. No symmetry on the outer side occurs. -/
theorem front_rotation_data {Ω : Set V} {B u : Field} {p ψ : Scalar} (dom : Domain Ω)
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {a o : V} {α : ℝ}
    (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {x : V} (ix : x∈Ω) (pos : 0 < |ψ x-α|)
    (covered : ∀ y∈Ω, |ψ y-α| < |ψ x-α| → variation (K a o) B y=0 ∧ act (K a o) ψ y=0)
    (t : ℝ) :
    let q := rotate a o t x
    q∈Ω ∧ ψ q=ψ x ∧ B q=tokamakTurn a t (B x) ∧
      grad ψ q=tokamakTurn a t (grad ψ x) ∧
      grad (totalPressure p B) q=tokamakTurn a t (grad (totalPressure p B) x) := by
  let D := inner Ω ψ α |ψ x-α|
  let A := rotate a o t
  have reg : grad ψ x≠0 := fun hz => (sub_ne_zero.mp (abs_pos.mp pos)) (axisValue _ (subset_closure ix) hz)
  have sx (w : V) (hw : w∈closure Ω) := smoothAt_of_near qs.flux.smoothFlux hw
  have hb (w : V) (hw : w∈closure Ω) := smoothAt_of_near eq.smoothB hw
  have reach := tokamak_regular_flux_front_closure dom.isOpen ix (sx x (subset_closure ix)).continuousAt pos reg
  have freq : ∃ᶠ y in 𝓝 x, y∈D := by
    have positive := ((sx x (subset_closure ix)).continuousAt.sub (continuousAt_const (y:=α))).abs.eventually
      (Ioi_mem_nhds pos)
    exact ((mem_closure_iff_frequently.mp reach).and_eventually positive).mono fun y h =>
      ⟨h.1.1,h.2,h.1.2⟩
  have data (y : V) (hy : y∈D) := inner_orbit dom eq qs axisValue covered hy t
  have ca (y : V) : ContinuousAt A y := (rotate_space a o t y).continuousAt
  have xc : A x∈closure Ω := isClosed_closure.mem_of_frequently_of_tendsto
    (freq.mono fun y hy => subset_closure (data y hy).1) (ca x)
  have level : ψ (A x)=ψ x := tendsto_nhds_unique_of_frequently_eq
    ((sx _ xc).continuousAt.comp (ca x)) (sx x (subset_closure ix)).continuousAt (freq.mono fun y hy => (data y hy).2.1)
  have ins := (tokamak_regular_level_geometry dom qs.flux ix reg).2.1 (show A x∈{y∈closure Ω | ψ y=ψ x} from ⟨xc,level⟩)
  have magnetic : B (A x)=tokamakTurn a t (B x) := tendsto_nhds_unique_of_frequently_eq
    ((hb _ xc).continuousAt.comp (ca x)) ((tokamakTurn a t).continuous.continuousAt.comp (hb x (subset_closure ix)).continuousAt)
    (freq.mono fun y hy => (data y hy).2.2.1)
  have gradEq (f : Scalar) (sf : ∀ w∈closure Ω, ContDiffAt ℝ ∞ f w)
      (invariant : ∀ y∈D, f (A y)=f y) : grad f (A x)=tokamakTurn a t (grad f x) := by
    have cg (w : V) (hw : w∈closure Ω) : ContinuousAt (grad f) w :=
      coordGradient.continuous.continuousAt.comp ((sf w hw).fderiv_right (m:=∞) (by simp)).continuousAt
    apply tendsto_nhds_unique_of_frequently_eq ((cg _ xc).comp (ca x))
      ((tokamakTurn a t).continuous.continuousAt.comp (cg x (subset_closure ix)))
    apply freq.mono
    intro y hy
    apply grad_rotate ((sf _ (subset_closure (data y hy).1)).differentiableAt (by simp))
    filter_upwards [(inner_open dom qs.flux _ _).mem_nhds hy] with q hq using invariant q hq
  refine ⟨ins,level,magnetic,gradEq ψ sx (fun y hy => (data y hy).2.1),?_⟩
  apply gradEq _ _ (fun y hy => (data y hy).2.2.2)
  intro w hw
  exact (contDiffAt_const.mul (smoothAt_of_near eq.smoothP hw)).add
    ((dotCLM.contDiff.contDiffAt.comp w (hb w hw)).clm_apply (hb w hw))

/-- The mark is simultaneously nondegenerate at every angle of the selected
true Killing orbit, with the two scalar derivatives exactly conserved. -/
theorem regular_pure_mark_rotation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (inside : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ g d : ℝ, g≠0 ∧ d≠0 ∧ ∀ t : ℝ,
      let q := rotate a o t y
      q∈Ω ∧ ψ q=ψ z ∧ alongB B q=g ∧ fderiv ℝ (totalPressure p B) q (grad ψ q)=d ∧
        LinearIndependent ℝ ![fderiv ℝ ψ q,fderiv ℝ (totalPressure p B) q] := by
  have reg : grad ψ z≠0 := fun hz => (sub_ne_zero.mp (abs_pos.mp pos)) (axisValue _ (subset_closure inside) hz)
  obtain ⟨y,iy,lv,g,d,_⟩ := regular_pure_mark dom eq qs inside reg nonconstant pure
  refine ⟨y,iy,lv,_,_,g,d,fun t => ?_⟩
  let q := rotate a o t y
  obtain ⟨iq,lq,bq,mq,rq⟩ := front_rotation_data dom eq qs axisValue iy (lv.symm ▸ pos) (lv.symm ▸ covered) t
  have gq : alongB B q=alongB B y := by
    rw [←total_along_field eq iq,←total_along_field eq iy,←eval_grad,←eval_grad,bq,rq,(tokamakTurn_rigid a t).1]
  have dq : fderiv ℝ (totalPressure p B) q (grad ψ q)=fderiv ℝ (totalPressure p B) y (grad ψ y) := by
    rw [←eval_grad,←eval_grad,mq,rq,(tokamakTurn_rigid a t).1]
  have level := lq.trans lv
  have qr : grad ψ q≠0 := fun hz => (sub_ne_zero.mp (abs_pos.mp pos)) (level.symm.trans (axisValue _ (subset_closure iq) hz))
  exact ⟨iq,level,gq,dq,label_independence eq qs iq qr (gq ▸ g)⟩

#print axioms front_rotation_data
#print axioms regular_pure_mark_rotation
end QSR.FrontMark
