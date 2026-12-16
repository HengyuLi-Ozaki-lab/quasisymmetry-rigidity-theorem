import QSR.Release2.front_coupling.marked_return
import QSR.TokamakFlowInvariants

/-! Dependence of the true-generator return on the measured magnetic coordinates. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.TokamakTaylor
open Matrix Set Function Metric Filter
open scoped Topology ContDiff

/-- Differentiating the actual return gives two independent constraints. The
magnetic push-forward annihilates the total-pressure direction even when the
magnetic covector vanishes on the generator. -/
theorem return_derivative_constraints {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {J : Set ℝ} {D : Set (ℝ×ℝ)} {F : Cyl→V} (patch : GeneratorFlowPatch Ω u J D F)
    {R : ℝ×ℝ→ℝ} (sr : ContDiffOn ℝ ∞ R D) (ret : ∀ w∈D,R w∈J ∧ F (R w,w)=F (0,w))
    {ψ₀ T₀ : ℝ} (lab : ∀ q∈J ×ˢ D, (ψ (F q)-ψ₀,totalPressure p B (F q)-T₀)=q.2)
    (bij : ∀ q∈J ×ˢ D, Bijective (fderiv ℝ F q)) {w : ℝ×ℝ} (hw : w∈D) :
    alongB B (F (0,w))*fderiv ℝ R w (0,1)=0 ∧
      ∀ v : ℝ×ℝ, (B (F (0,w)) ⬝ᵥ u (F (0,w)))*fderiv ℝ R w v=0 := by
  let z := (R w,w)
  let z₀ := ((0:ℝ),w)
  have zmem : z∈J ×ˢ D := ⟨(ret w hw).1,hw⟩
  have zeroMem : z₀∈J ×ˢ D := ⟨patch.zeroMem,hw⟩
  have vel : fderiv ℝ F z et=u (F z) := patch.velocity z zmem
  have vel₀ : fderiv ℝ F z₀ et=u (F z₀) := patch.velocity z₀ zeroMem
  have same : F z=F z₀ := (ret w hw).2
  have d := ((patch.regular z zmem).differentiableAt (by norm_num)).hasFDerivAt
  have d₀ := ((patch.regular z₀ zeroMem).differentiableAt (by norm_num)).hasFDerivAt
  have dr := ((sr.contDiffAt (patch.labelsOpen.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have germ : (fun y => F (R y,y)) =ᶠ[𝓝 w] fun y => F (0,y) :=
    Filter.mem_of_superset (patch.labelsOpen.mem_nhds hw) (fun y hy => (ret y hy).2)
  have chain := d.comp (f:=fun y => (R y,y)) w (dr.prodMk (hasFDerivAt_id w))
  have base := d₀.comp w (hasFDerivAt_prodMk_right (0:ℝ) w)
  have endpoint (v : ℝ×ℝ) : fderiv ℝ R w v • u (F z₀)+fderiv ℝ F z (0,v)=fderiv ℝ F z₀ (0,v) := by
    have e := DFunLike.congr_fun (germ.fderiv_eq (𝕜:=ℝ)) v
    change fderiv ℝ (F ∘ fun y => (R y,y)) w v = fderiv ℝ (F ∘ Prod.mk (0:ℝ)) w v at e
    rw [chain.fderiv,base.fderiv] at e
    change fderiv ℝ F z (fderiv ℝ R w v,v)=fderiv ℝ F z₀ (0,v) at e
    have split : ((fderiv ℝ R w v,v):Cyl)=fderiv ℝ R w v • et+(0,v) := by simp [et]
    rwa [split,map_add,map_smul,vel,same] at e
  constructor
  · obtain ⟨b,hb⟩ := (bij z₀ zeroMem).2 (B (F z₀))
    have push := strongQS_generator_pushes_magnetic_field dom eq qs patch hw zmem.1 hb
    change fderiv ℝ F z b=B (F z) at push
    rw [same,←hb] at push
    have split : b=b.1 • et+(0,b.2) := by simp [et]
    rw [split,map_add,map_smul,map_add,map_smul,vel,vel₀,same] at push
    have dv := (endpoint b.2)
    rw [add_left_cancel push,add_eq_right] at dv
    have un : u (F z₀)≠0 := fun e => (show et≠(0:Cyl) by simp [et]) ((bij z₀ zeroMem).1
      ((patch.velocity z₀ zeroMem).trans (e.trans (map_zero (fderiv ℝ F z₀)).symm)))
    have kill := (smul_eq_zero.mp dv).resolve_right un
    have ip := patch.inside z₀ zeroMem
    have fp := (smoothAt_of_near qs.flux.smoothFlux (subset_closure ip)).differentiableAt (by simp)
    have tp : DifferentiableAt ℝ (totalPressure p B) (F z₀) := by
      have bp := (smoothAt_of_near eq.smoothB (subset_closure ip)).differentiableAt (by simp)
      exact ((differentiableAt_const (2:ℝ)).mul ((smoothAt_of_near eq.smoothP (subset_closure ip)).differentiableAt
        (by simp))).add ((dotCLM.differentiableAt.comp _ bp).clm_apply bp)
    let obs := fun x => (ψ x-ψ₀,totalPressure p B x-T₀)
    have labs : obs ∘ F =ᶠ[𝓝 z₀] Prod.snd :=
      Filter.mem_of_superset ((patch.timeOpen.prod patch.labelsOpen).mem_nhds zeroMem) fun q h => lab q h
    have ld := ((fp.hasFDerivAt.comp z₀ d₀).sub_const ψ₀).prodMk ((tp.hasFDerivAt.comp z₀ d₀).sub_const T₀)
    have labd := DFunLike.congr_fun (labs.fderiv_eq (𝕜:=ℝ)) b
    change fderiv ℝ (fun x => ((ψ ∘ F) x-ψ₀,(totalPressure p B ∘ F) x-T₀)) z₀ b=_ at labd
    rw [ld.fderiv,fderiv_snd] at labd
    change (fderiv ℝ ψ (F z₀) (fderiv ℝ F z₀ b),fderiv ℝ (totalPressure p B) (F z₀) (fderiv ℝ F z₀ b))=b.2 at labd
    have f0 : fderiv ℝ ψ (F z₀) (B (F z₀))=0 := (eval_grad ..).symm.trans (qs.flux.fieldTangent _ ip)
    rw [hb,f0,total_along_field eq ip] at labd
    have scale : b.2=alongB B (F z₀) • ((0,1):ℝ×ℝ) := by simp [←labd]
    rwa [scale,map_smul,smul_eq_mul] at kill
  · intro v
    have push := congrArg (fun k => B (F z₀) ⬝ᵥ k) (endpoint v)
    have ob := (strongQS_generator_flow_observations dom eq qs patch zmem.1 hw).2.2 v
    change B (F z) ⬝ᵥ fderiv ℝ F z (0,v)=B (F z₀) ⬝ᵥ fderiv ℝ F z₀ (0,v) at ob
    rw [same] at ob
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,ob,add_eq_right] at push
    exact (mul_comm ..).trans push

/-- On any product-norm disk where the base magnetic pressure derivative is
nonzero, the same return time is a smooth function of flux alone. -/
theorem return_depends_on_flux {R : ℝ×ℝ→ℝ} {r : ℝ} (rp : 0<r)
    (sR : ContDiffOn ℝ ∞ R (ball 0 r)) (zero : ∀ w∈ball 0 r, fderiv ℝ R w (0,1)=0) :
    ∃ H : ℝ→ℝ, ContDiffOn ℝ ∞ H (Ioo (-r) r) ∧ ∀ w∈ball 0 r, R w=H w.1 := by
  let H := fun t : ℝ => R (t,0)
  have inDisk {a b : ℝ} (ha : a∈Ioo (-r) r) (hb : b∈Ioo (-r) r) : (a,b)∈ball (0:ℝ×ℝ) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    exact ⟨abs_lt.mpr ha,abs_lt.mpr hb⟩
  have intervals {a b : ℝ} (h : (a,b)∈ball (0:ℝ×ℝ) r) : a∈Ioo (-r) r ∧ b∈Ioo (-r) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact ⟨abs_lt.mp h.1,abs_lt.mp h.2⟩
  have z : (0:ℝ)∈Ioo (-r) r := ⟨neg_lt_zero.mpr rp,rp⟩
  refine ⟨H,fun k hk => ((sR.contDiffAt (isOpen_ball.mem_nhds (inDisk hk z))).comp k
    (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt,?_⟩
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := intervals h
  have d (t : ℝ) (ht : t∈Ioo (-r) r) : HasDerivAt (fun j => R (a,j)) 0 t := by
    have hp := inDisk ha ht
    have arg := (hasDerivAt_const t a).prodMk (hasDerivAt_id t)
    exact zero (a,t) hp ▸ ((sR.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t arg
  have bound := (convex_Ioo (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun _ => (0:ℝ)) (fun t ht => (d t ht).hasDerivWithinAt) (C:=0) (fun _ _ => by simp) z hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using bound))

#print axioms return_derivative_constraints
#print axioms return_depends_on_flux
end QSR.FrontMark
