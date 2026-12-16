import QSR.Release2.front_residuals.elliptic_columns

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.FrontInvariant QSR.ProjectedTransport
open QSR.CircleElimination QSR.TokamakTaylor QSR.FrontGreen T1SecondOrderNorms
open Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval
open private radial_der angle_der from QSR.Release2.circle_front_linear.circle_energy
open private smoothCorrected from QSR.Release2.front_coordinates.cartesian_rows

def place (r₀ l₀ l s t : ℝ) : QSR.TokamakTaylor.Cyl := (t,s-r₀,l-l₀)
def physicalPoint (F : QSR.TokamakTaylor.Cyl→V) (H : ℝ→ℝ) (r₀ l₀ l s t : ℝ) :=
  periodicPosition F H (place r₀ l₀ l s t)

theorem sampled_columns {G : QSR.TokamakTaylor.Cyl→ℝ} {k : ℝ→Loop 1}
    {l₀ r₀ l s t : ℝ} (diff : DifferentiableAt ℝ G (place r₀ l₀ l s t))
    (trace : (fun v : Three => k v.1 v.2) =ᶠ[𝓝 (l,s,t)]
        (fun v => G (place r₀ l₀ v.1 v.2.1 v.2.2))) :
    let L := fderiv ℝ G (place r₀ l₀ l s t)
    k l (s,t)=G (place r₀ l₀ l s t) ∧
    (k l).dt (s,t)=L (1,0,0) ∧ (k l).dr (s,t)=L (0,1,0) ∧
    (dr (k l).val (s,t))=L (0,1,0) ∧
    deriv (fun v => G (place r₀ l₀ v s t)) l=L (0,0,1) := by
  intro L
  have aθ := (hasDerivAt_id t).prodMk ((hasDerivAt_const t (s-r₀)).prodMk (hasDerivAt_const t (l-l₀)))
  have ar := (hasDerivAt_const s t).prodMk (((hasDerivAt_id s).sub_const r₀).prodMk (hasDerivAt_const s (l-l₀)))
  have al := (hasDerivAt_const l t).prodMk ((hasDerivAt_const l (s-r₀)).prodMk ((hasDerivAt_id l).sub_const l₀))
  have pt : (fun b => k l (s,b)) =ᶠ[𝓝 t] (fun b => G (place r₀ l₀ l s b)) :=
    trace.comp_tendsto (show Tendsto (fun b => (l,s,b)) (𝓝 t) (𝓝 (l,s,t)) from
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).tendsto)
  have pr : (fun b => k l (b,t)) =ᶠ[𝓝 s] (fun b => G (place r₀ l₀ l b t)) :=
    trace.comp_tendsto (show Tendsto (fun b => (l,b,t)) (𝓝 s) (𝓝 (l,s,t)) from
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).tendsto)
  have dt : (k l).dt (s,t)=L (1,0,0) := (angle_der (k l).smooth s t).unique
    ((diff.hasFDerivAt.comp_hasDerivAt t aθ).congr_of_eventuallyEq pt)
  have dr₀ := (diff.hasFDerivAt.comp_hasDerivAt s ar).congr_of_eventuallyEq pr
  exact ⟨trace.self_of_nhds,dt,(radial_der (k l).smooth s t).unique dr₀,dr₀.deriv,
    (diff.hasFDerivAt.comp_hasDerivAt l al).deriv⟩

theorem smooth_original {Ω : Set V} {B u : Field} {p ψ : Scalar} (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) (a o : V) {x : V} (hx : x∈Ω) :
    ContDiffAt ℝ ∞ (act (K a o) ψ) x ∧ ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun z => corrected (K a o) B p z i) x := by
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  exact ⟨((smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)).fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt,
    fun i => contDiffAt_pi.mp (smoothCorrected eq a o hx) i⟩

theorem compact_field_laplacian {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {b : ℝ} (br : b<r) :
    ∃ C>0, ∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) b,∀ a o : V, let x := periodicPosition F H q
      let U := corrected (K a o) B p
      ∀ i : Fin 3,(tokamakLaplacian (fun z => U z i) x)^2≤C*QSR.FrontBox.firstMass U (act (K a o) ψ) x := by
  let E := periodicPosition F H
  let D := Icc (0:ℝ) 1 ×ˢ closedBall (0:Plane) b
  let T := totalPressure p B
  have ok {q : QSR.TokamakTaylor.Cyl} (hq : q∈D) : q.2∈ball (0:Plane) r := closedBall_subset_ball br hq.2
  have compact : IsCompact (E '' D) := (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (fun q hq => (ch.periodic_fields dom eq qs (q:=q) (ok hq)).2.1.continuousAt.continuousWithinAt)
  have inside : E '' D⊆Ω := by rintro _ ⟨q,hq,rfl⟩; exact (ch.periodic_fields dom eq qs (q:=q) (ok hq)).1
  have reg : ∀ x∈E '' D,grad ψ x≠0 := by
    rintro x ⟨q,hq,rfl⟩ vanish
    have sf := (ch.periodic_fields dom eq qs (q:=q) (ok hq)).2.1.differentiableAt (by simp)
    have sp := (smoothAt_of_near qs.flux.smoothFlux (subset_closure (inside ⟨q,hq,rfl⟩))).differentiableAt (by simp)
    have physical : (fun z => (ψ ∘ E) z-ψ y) =ᶠ[𝓝 q] (fun z : QSR.TokamakTaylor.Cyl => z.2.1) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (ok hq))] with z hz
      exact congrArg Prod.fst (ch.periodic_fields dom eq qs (q:=z) hz).2.2.1
    let rd := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
    have rd' : fderiv ℝ (fun z : QSR.TokamakTaylor.Cyl => z.2.1) q=rd := rd.fderiv
    have dl := physical.fderiv_eq (𝕜:=ℝ)
    rw [((sp.hasFDerivAt.comp q sf.hasFDerivAt).sub_const _).fderiv,rd'] at dl
    have one := DFunLike.congr_fun dl ((0,1,0):QSR.TokamakTaylor.Cyl)
    change fderiv ℝ ψ (E q) (fderiv ℝ E q (0,1,0))=1 at one
    rw [←eval_grad,vanish,dotProduct_zero] at one
    exact zero_ne_one one
  obtain ⟨_,C,_,sub,_,cp,bound⟩ := QSR.FrontBox.compact_regular_elliptic dom eq qs compact inside reg
  exact ⟨C,cp,fun q hq => bound _ (sub ⟨q,hq,rfl⟩)⟩

#print axioms sampled_columns
#print axioms compact_field_laplacian
end QSR.FrontResidual
