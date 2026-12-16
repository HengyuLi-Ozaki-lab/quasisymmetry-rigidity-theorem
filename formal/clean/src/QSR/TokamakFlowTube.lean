import QSR.TokamakAngularGenerator
import QSR.TokamakClockFlow

/-! Actual smooth generator trajectories covering an entire magnetic axis with
one common positive return time on a transverse disk of true magnetic labels. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.VacuumRank QSR.TokamakTaylor Matrix Set Metric Filter Function
open scoped ContDiff Topology Interval

private theorem immersion_of_labels {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {J : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V} (patch : GeneratorFlowPatch Ω u J D F)
    (smooth : ContDiffOn ℝ ∞ F (J ×ˢ D)) {H : ℝ}
    (labels : ∀ q ∈ J ×ˢ D, (strength B (F q)-H,alongB B (F q)) = q.2)
    (pair : ∀ w ∈ D, B (F (0,w)) ⬝ᵥ u (F (0,w)) ≠ 0) {q : Cyl} (mq : q ∈ J ×ˢ D) :
    Function.Bijective (fderiv ℝ F q) ∧ ∃ e : PartialHomeomorph Cyl V,
      (e : Cyl → V) = F ∧ q ∈ e.source ∧ ContDiffAt ℝ ∞ e.symm (F q) := by
  let C := fun x : V => u x ⬝ᵥ B x
  let w := q.2
  let path := fun t : ℝ => F (t,w)
  have dC (t : ℝ) (ht : t ∈ J) : HasDerivAt (C ∘ path) 0 t := by
    have m : (t,w) ∈ J ×ˢ D := ⟨ht,mq.2⟩
    have px := patch.inside _ m
    have dp : HasDerivAt path (u (path t)) t := by
      rw [← patch.velocity _ m]
      exact ((patch.regular _ m).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
    have du := (smoothAt_of_near hq.smoothU (subset_closure px)).differentiableAt (by simp)
    have db := (smoothAt_of_near he.smoothB (subset_closure px)).differentiableAt (by simp)
    have dx : DifferentiableAt ℝ C (path t) := (dotCLM.differentiableAt.comp _ du).clm_apply db
    have g := neg_eq_of_add_eq_zero_right (hq.covectorEq _ px)
    have v0 : fderiv ℝ C (path t) (u (path t)) = 0 := by
      rw [← eval_grad,← g,dotProduct_neg,dot_cross_self,neg_zero]
    rw [← v0]
    exact dx.hasFDerivAt.comp_hasDerivAt t dp
  have bound := patch.timeConvex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (fun t ht => (dC t ht).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) patch.zeroMem mq.1
  have conserved : C (F q) = C (F (0,w)) := by simpa [← dist_eq_norm,path] using bound
  have un : u (F q) ≠ 0 := by
    intro z
    apply pair w mq.2
    rw [dotProduct_comm]
    change C (F (0,w)) = 0
    rw [← conserved,show C (F q) = u (F q) ⬝ᵥ B (F q) from rfl,z,zero_dotProduct]
  have op := patch.timeOpen.prod patch.labelsOpen
  have fs := smooth.contDiffAt (op.mem_nhds mq)
  have fd := (fs.differentiableAt (by simp)).hasFDerivAt
  have data := data_smooth (smoothAt_of_near he.smoothB (subset_closure (patch.inside _ mq)))
  let obs := fun y => (strength B y-H,alongB B y)
  have od : DifferentiableAt ℝ obs (F q) :=
    ((data.1.differentiableAt (by simp)).sub_const H).prodMk (data.2.1.differentiableAt (by simp))
  have germ : obs ∘ F =ᶠ[𝓝 q] Prod.snd := Filter.mem_of_superset (op.mem_nhds mq) (fun y hy => labels y hy)
  have ij : Function.Injective (fderiv ℝ F q) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,z⟩ h
    have e := DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) (t,z)
    rw [(od.hasFDerivAt.comp q fd).fderiv,fderiv_snd] at e
    change fderiv ℝ obs (F q) (fderiv ℝ F q (t,z)) = z at e
    change fderiv ℝ F q (t,z) = 0 at h
    obtain rfl : z = 0 := by simpa only [h,map_zero] using e.symm
    have scale : (t,(0:ℝ × ℝ)) = t • ((1,0) : Cyl) := by simp
    rw [scale,map_smul,patch.velocity q mq] at h
    obtain rfl := (smul_eq_zero.mp h).resolve_right un
    rfl
  have dims : Module.finrank ℝ Cyl = Module.finrank ℝ V := by simp [Cyl,V,Module.finrank_prod]
  have bij : Function.Bijective (fderiv ℝ F q) := ⟨ij,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ F q).toLinearMap) dims).mp ij⟩
  let L := (LinearEquiv.ofBijective (fderiv ℝ F q).toLinearMap bij).toContinuousLinearEquiv
  have der : HasFDerivAt F (L : Cyl →L[ℝ] V) q := fd
  have one : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  exact ⟨bij,fs.toPartialHomeomorph F der one,rfl,fs.mem_toPartialHomeomorph_source der one,
    fs.to_localInverse der one⟩

/-- A full original strong-QS input produces a joint smooth flow patch encoding
two actual magnetic labels. The open time interval covers the entire central
axis and every trajectory in a positive-radius disk returns at the same time. -/
theorem strongQS_axis_regular_periodic_flow_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (J : Set ℝ) (r T H : ℝ) (F : Cyl → V), 0 < r ∧ 0 < T ∧ T ∈ J ∧ 0 < H ∧
      GeneratorFlowPatch Ω u J (ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r) ∧
      (∀ q ∈ J ×ˢ ball 0 r, (strength B (F q) - H, alongB B (F q)) = q.2) ∧
      {x ∈ closure Ω | grad ψ x = 0} = (fun t : ℝ => F (t,0)) '' J ∧
      (∀ w ∈ ball 0 r, F (T,w) = F (0,w)) ∧ ∀ q ∈ J ×ˢ ball 0 r,
        Function.Bijective (fderiv ℝ F q) ∧ ∃ e : PartialHomeomorph Cyl V,
          (e : Cyl → V) = F ∧ q ∈ e.source ∧ ContDiffAt ℝ ∞ e.symm (F q) := by
  let L := 2*Real.pi
  have lp : 0 < L := Real.two_pi_pos
  let I := Ioo (-L-1) (L+1)
  obtain ⟨γ,H,O,r₀,P,v,hγ,axis,hH,oO,covered,rp,ps,dom,mid,obs,seam,vs,gen⟩ :=
    strongQS_axis_generator_in_magnetic_labels ho he hq (K := Icc (-L-1) (L+1)) isCompact_Icc
  have sub : I ⊆ O := fun z hz => covered ⟨hz.1.le,hz.2.le⟩
  have oI : IsOpen I := isOpen_Ioo
  have cI : Convex ℝ I := convex_Ioo _ _
  have lm : -L ∈ I := ⟨by linarith, by linarith⟩
  have rm : L ∈ I := ⟨by linarith, by linarith⟩
  have zm : (0:ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have lr : -L ≤ L := by linarith
  have seg0 : (0:ℝ) ∈ uIcc (-L) L := by rw [uIcc_of_le lr]; exact ⟨by linarith,lp.le⟩
  let D := ball (0 : ℝ × ℝ) r₀
  have D₀ : 0 ∈ D := mem_ball_self rp
  have inc : I ×ˢ D ⊆ O ×ˢ D := prod_mono_left sub
  have smoothP q (m : q ∈ I ×ˢ D) := ps.contDiffAt ((oO.prod isOpen_ball).mem_nhds (inc m))
  have smoothV q (m : q ∈ I ×ˢ D) := vs.contDiffAt ((oO.prod isOpen_ball).mem_nhds (inc m))
  have vn q (m : q ∈ I ×ˢ D) := (gen q (inc m)).1
  obtain ⟨J,ρ,Q,inv⟩ := tokamak_uniform_clock_inverse oI isOpen_ball cI D₀ lm rm seg0 smoothV vn
  let F := fun q : Cyl => P (Q q,q.2)
  obtain ⟨patch,first,center⟩ := tokamak_clock_generator_flow_patch inv (dom.mono inc (Subset.rfl))
    smoothP (fun q m => (gen q (inc m)).2.symm)
  have args (q : Cyl) (m : q ∈ J ×ˢ ball 0 ρ) : (Q q,q.2) ∈ I ×ˢ D :=
    ⟨inv.angleIn q m, inv.labelsIn m.2⟩
  have trueLabels (q : Cyl) (m : q ∈ J ×ˢ ball 0 ρ) :
      (strength B (F q)-H,alongB B (F q)) = q.2 := obs _ (inc (args q m))
  have smoothF (q : Cyl) (m : q ∈ J ×ˢ ball 0 ρ) : ContDiffAt ℝ ∞ F q :=
    (smoothP _ (args q m)).comp q ((inv.regular q m).prodMk contDiffAt_snd)
  let clock := tokamakAngleClock v
  let C := fun s : ℝ => clock (s,(0 : ℝ × ℝ))
  have getClock s w (hs : s ∈ I) (hw : w ∈ D) :=
    tokamak_angle_clock_smooth oI isOpen_ball cI zm smoothV vn hs hw
  have inIcc : Icc (-L) L ⊆ I := by intro s hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have cinj : InjOn C (Icc (-L) L) := by
    intro s hs t ht eqn
    have eq := congrArg (fun j => Q (j,(0 : ℝ × ℝ))) eqn
    change Q (clock (s,0),0) = Q (clock (t,0),0) at eq
    rw [inv.centerAngle s (uIcc_of_le lr ▸ hs),inv.centerAngle t (uIcc_of_le lr ▸ ht)] at eq
    exact eq
  have contC : ContinuousOn C (Icc (-L) L) := fun s hs =>
    (getClock s 0 (inIcc hs) D₀).2.1.continuousAt.continuousWithinAt
  have c0 : C 0 = 0 := by simp [C,clock,tokamakAngleClock]
  have ends : ∃ s ∈ uIcc (-L) L, 0 < C s ∧ γ s = γ 0 := by
    have zc : (0:ℝ) ∈ Icc (-L) L := ⟨by linarith,lp.le⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' lr contC cinj with mono|anti
    · refine ⟨L,right_mem_uIcc, c0 ▸ mono zc (right_mem_Icc.mpr lr) lp,?_⟩
      exact (hγ.2.2 L 0).mpr ⟨1,by simp [L]⟩
    · refine ⟨-L,left_mem_uIcc,c0 ▸ anti (left_mem_Icc.mpr lr) zc (by linarith),?_⟩
      exact (hγ.2.2 (-L) 0).mpr ⟨-1,by simp [L]⟩
  obtain ⟨s,hs,positive,same⟩ := ends
  have si := cI.ordConnected.uIcc_subset lm rm hs
  let T := fun w : ℝ × ℝ => clock (s,w)
  have tc (w : ℝ × ℝ) (hw : w ∈ D) : ContDiffAt ℝ ∞ T w :=
    ((getClock s w si hw).1).comp w (contDiffAt_const.prodMk contDiffAt_id)
  have timeNear : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), T w ∈ J :=
    (tc 0 D₀).continuousAt.tendsto (inv.timeOpen.mem_nhds (inv.covers s hs))
  have b₀ : B (F (0,0)) ⬝ᵥ u (F (0,0)) ≠ 0 := by
    have f₀ : F (0,0) = γ 0 := (first 0 (mem_ball_self inv.radiusPos)).trans (mid 0 (sub zm))
    have marked : γ 0 ∈ {x ∈ closure Ω | grad ψ x = 0} := axis ▸ mem_range_self 0
    obtain ⟨k,h,kn,hp,geo⟩ := strongQS_axis_geometry ho he hq
    obtain ⟨rel,len,_,_⟩ := geo _ marked.1 marked.2
    rw [f₀,rel,dotProduct_smul,smul_eq_mul,len]
    exact mul_ne_zero kn hp.ne'
  have fbase := (smoothF (0,0) ⟨inv.zeroMem,mem_ball_self inv.radiusPos⟩).comp
    (0 : ℝ × ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  have xm := subset_closure (patch.inside (0,0) ⟨inv.zeroMem,mem_ball_self inv.radiusPos⟩)
  have bs := (smoothAt_of_near he.smoothB xm).comp (0 : ℝ × ℝ) fbase
  have us := (smoothAt_of_near hq.smoothU xm).comp (0 : ℝ × ℝ) fbase
  have nb : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), B (F (0,w)) ⬝ᵥ u (F (0,w)) ≠ 0 :=
    ((dotCLM.contDiff.contDiffAt.comp _ bs).clm_apply us).continuousAt.eventually_ne b₀
  have close : (fun w : ℝ × ℝ => P (s,w)) =ᶠ[𝓝 0] fun w => P (0,w) :=
    seam s (sub si) 0 (sub zm) same
  have near : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), w ∈ ball 0 ρ ∧ T w ∈ J ∧
      B (F (0,w)) ⬝ᵥ u (F (0,w)) ≠ 0 ∧ P (s,w) = P (0,w) := by
    filter_upwards [ball_mem_nhds 0 inv.radiusPos,timeNear,nb,close] with w wr wt n sec
      using ⟨wr,wt,n,sec⟩
  obtain ⟨r,rpos,small⟩ := Metric.mem_nhds_iff.mp near
  have incl : ball (0 : ℝ × ℝ) r ⊆ ball 0 ρ := fun w hw => (small hw).1
  have patch' : GeneratorFlowPatch Ω u J (ball 0 r) F :=
    ⟨inv.timeOpen,inv.timeConvex,inv.zeroMem,isOpen_ball,fun q m => patch.inside q ⟨m.1,incl m.2⟩,
    fun q m => patch.regular q ⟨m.1,incl m.2⟩,fun q m => patch.velocity q ⟨m.1,incl m.2⟩⟩
  have returns w (hw : w ∈ ball (0 : ℝ × ℝ) r) : F (T w,w) = F (0,w) := by
    change P (Q (tokamakAngleClock v (s,w),w),w) = F (0,w)
    rw [inv.angleAtClock s si w (incl hw)]
    exact (small hw).2.2.2.trans (first w (incl hw)).symm
  have coord : InjOn (fun w => (strength B (F (0,w)),alongB B (F (0,w)))) (ball 0 r) := by
    intro w hw z hz equal
    have ew := trueLabels (0,w) ⟨inv.zeroMem,incl hw⟩
    have ez := trueLabels (0,z) ⟨inv.zeroMem,incl hz⟩
    exact ew.symm.trans ((congrArg (fun p : ℝ × ℝ => (p.1-H,p.2)) equal).trans ez)
  obtain ⟨_,unique⟩ := strongQS_generator_return_time_constant ho he hq patch' (convex_ball _ _)
    (fun w hw => (tc w (inv.labelsIn (incl hw))).differentiableAt (by simp))
    (fun w hw => (small hw).2.1) (fun w hw => ⟨w,hw,returns w hw⟩) coord (fun w hw => (small hw).2.2.1)
  refine ⟨J,r,C s,H,F,rpos,positive,inv.covers s hs,hH,patch',
    fun q m => (smoothF q ⟨m.1,incl m.2⟩).contDiffWithinAt,
    fun q m => trueLabels q ⟨m.1,incl m.2⟩,?_,?_,?_⟩
  · apply Subset.antisymm
    swap
    · rintro y ⟨t,ht,rfl⟩
      rw [← axis]
      exact ⟨Q (t,0),(mid _ (sub (inv.angleIn (t,0) ⟨ht,mem_ball_self inv.radiusPos⟩))).symm⟩
    have per : Function.Periodic γ L := fun j => (hγ.2.2 _ _).mpr ⟨1,by simp [L]⟩
    intro x hx
    rw [← axis,← per.image_Icc lp 0] at hx
    obtain ⟨θ,bounds,rfl⟩ := hx
    have θseg : θ ∈ uIcc (-L) L := by rw [uIcc_of_le lr]; exact ⟨by linarith [bounds.1],by simpa using bounds.2⟩
    exact ⟨C θ,inv.covers θ θseg,(center θ θseg).trans (mid θ (sub (cI.ordConnected.uIcc_subset lm rm θseg)))⟩
  · intro w hw
    change F (T 0,w) = F (0,w)
    rw [← unique w hw 0 (mem_ball_self rpos)]
    exact returns w hw

  · intro q mq
    exact immersion_of_labels he hq patch' (fun y m => (smoothF y ⟨m.1,incl m.2⟩).contDiffWithinAt)
      (fun y m => trueLabels y ⟨m.1,incl m.2⟩) (fun w hw => (small hw).2.2.1) mq

/-- The smooth flow, its magnetic labels and a simultaneous positive return time. -/
theorem strongQS_axis_smooth_periodic_flow_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (J : Set ℝ) (r T H : ℝ) (F : Cyl → V), 0 < r ∧ 0 < T ∧ T ∈ J ∧ 0 < H ∧
      GeneratorFlowPatch Ω u J (ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r) ∧
      (∀ q ∈ J ×ˢ ball 0 r, (strength B (F q) - H, alongB B (F q)) = q.2) ∧
      {x ∈ closure Ω | grad ψ x = 0} ⊆ (fun t : ℝ => F (t,0)) '' J ∧
      ∀ w ∈ ball 0 r, F (T,w) = F (0,w) := by
  obtain ⟨J,r,T,H,F,hr,hT,mT,hH,patch,sm,obs,axis,ret,_⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  exact ⟨J,r,T,H,F,hr,hT,mT,hH,patch,sm,obs,axis.subset,ret⟩

#print axioms strongQS_axis_regular_periodic_flow_tube
#print axioms strongQS_axis_smooth_periodic_flow_tube
end QSR.Target
