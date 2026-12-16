import QSR.Release2.circle_front_linear.mean_pullback
import QSR.Release2.circle_front_linear.nemytskii
import QSR.Release2.mb.complete_continuity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The complete flow of a smooth periodic field on the Euclidean cover. -/
noncomputable section
namespace QSR.MagneticWiener.FlowExistence
open QSR.CommutingFlows Filter Set Metric MeasureTheory
open scoped Topology ContDiff NNReal
open private complete_solution uniq from QSR.Release2.mb.commuting_global
open private repr_value descended_continuous same_shift from QSR.Release2.circle_front_linear.mean_pullback

private theorem bound_periodic {E : Type*} [NormedAddCommGroup E] {f : PhysicalSpace → E}
    (per : CoverPeriodic f) (cont : Continuous f) : ∃ C : ℝ≥0, ∀ x, ‖f x‖₊≤C := by
  let g : C(Torus,E) := ⟨fun p => f (representative p),descended_continuous per cont⟩
  refine ⟨‖g‖₊,fun x => ?_⟩
  change ‖f x‖≤‖g‖
  simpa only [g,ContinuousMap.coe_mk,repr_value per] using g.norm_coe_le_norm (physicalPoint x)

theorem fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PhysicalSpace→E} (per : CoverPeriodic f) : CoverPeriodic (fderiv ℝ f) := by
  intro x y same
  have shift : (fun z => f (z+(y-x)))=f := funext fun z => per _ _ (same_shift same _)
  have eqn := congrArg (fun g => fderiv ℝ g x) shift
  dsimp only at eqn
  rw [fderiv_comp_add_right] at eqn
  simpa only [add_sub_cancel] using eqn.symm

theorem periodic_bounds {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (py : CoverPeriodic Y) : ∃ C L : ℝ≥0, (∀ x, ‖Y x‖≤C) ∧ LipschitzWith L Y := by
  obtain ⟨C,cap⟩ := bound_periodic py sy.continuous
  obtain ⟨L,lip⟩ := bound_periodic (fderiv_periodic py) (sy.continuous_fderiv (by simp))
  exact ⟨C,L,cap,lipschitzWith_of_nnnorm_fderiv_le (sy.differentiable (by simp)) lip⟩

private theorem jointly_continuous {Y : PhysicalSpace→PhysicalSpace} (F : GlobalFlow Y)
    {L : ℝ≥0} (lip : LipschitzWith L Y) : Continuous (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let upper := fun z : ℝ×PhysicalSpace => dist z.2 q.2 * Real.exp (L*|z.1|) +
    dist (F.atTime z.1 q.2) (F.atTime q.1 q.2)
  have temporal : ContinuousAt (fun z : ℝ×PhysicalSpace => F.atTime z.1 q.2) q :=
    (F.velocity q.2 q.1).continuousAt.comp continuousAt_fst
  have control : ContinuousAt upper q :=
    (((continuousAt_snd.dist continuousAt_const).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_fst.abs)))).add
        (temporal.dist continuousAt_const)
  have zero : upper q=0 := by simp [upper]
  have cap (z : ℝ×PhysicalSpace) : dist (F.atTime z.1 z.2) (F.atTime q.1 q.2)≤upper z :=
    (dist_triangle _ (F.atTime z.1 q.2) _).trans (add_le_add_right (global_flow_distance F lip _ _ _) _)
  change Tendsto _ (𝓝 q) (𝓝 _)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (zero ▸ control.tendsto)
    (fun _ => dist_nonneg) cap

private theorem time_smooth {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (F : GlobalFlow Y) (x : PhysicalSpace) : ContDiff ℝ ∞ (fun t => F.atTime t x) := by
  let curve := fun t => F.atTime t x
  have dc : Differentiable ℝ curve := fun t => (F.velocity x t).differentiableAt
  have ode : deriv curve=Y ∘ curve := funext fun t => (F.velocity x t).deriv
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr dc.continuous
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one]
    change ContDiff ℝ ((n:WithTop ℕ∞)+1) curve
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨dc,by simp,?_⟩
    rw [ode]
    exact (sy.of_le (WithTop.coe_le_coe.mpr le_top)).comp ih

/-- These data arise from periodicity and smoothness alone, with joint C⁰
and quantitative initial-data stability. The time curves are C∞. -/
theorem periodic_complete_flow {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (py : CoverPeriodic Y) :
    ∃ (F : GlobalFlow Y) (L : ℝ≥0), Continuous (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2) ∧
      (∀ x, ContDiff ℝ ∞ (fun t => F.atTime t x)) ∧
      (∀ x y t, dist (F.atTime t x) (F.atTime t y)≤dist x y*Real.exp (L*|t|)) ∧
      (∀ t x y, physicalPoint x=physicalPoint y → F.atTime t y=F.atTime t x+(y-x)) := by
  obtain ⟨C,L,cap,lip⟩ := periodic_bounds sy py
  choose γ zero vel using complete_solution lip cap
  let F : GlobalFlow Y := ⟨fun t x => γ x t,zero,vel,by
    intro x t s
    have der (r : ℝ) : HasDerivAt (fun q => γ x (q+s)) (Y (γ x (r+s))) r :=
      HasDerivAt.comp_add_const r s (vel x (r+s))
    exact congrFun (uniq (r:=0) lip (vel (γ x s)) der (by simpa using zero (γ x s))) t⟩
  refine ⟨F,L,jointly_continuous F lip,time_smooth sy F,global_flow_distance F lip,?_⟩
  intro t x y same
  have d (s : ℝ) : HasDerivAt (fun q => F.atTime q x+(y-x)) (Y (F.atTime s x+(y-x))) s := by
    rw [py _ _ (same_shift same _)]
    exact (F.velocity x s).add_const _
  exact congrFun (uniq (r:=0) lip (F.velocity y) d (by simp only [F.zero,add_sub_cancel])) t

abbrev UnitTime := Icc (0:ℝ) 1
abbrev Paths (E : Type) [TopologicalSpace E] := C(UnitTime,E)

def substitute {F : Type} [TopologicalSpace F] (Y : PhysicalSpace→F) (cy : Continuous Y)
    (u : Paths PhysicalSpace) : Paths F := (⟨Y,cy⟩ : C(PhysicalSpace,F)).comp u

abbrev Curve := Paths PhysicalSpace

private def extendPath (u : Curve) (s : ℝ) : PhysicalSpace :=
  u (Set.projIcc 0 1 zero_le_one s)

private theorem ext_cont (u : Curve) : Continuous (extendPath u) :=
  u.continuous.comp continuous_projIcc

private def primitive (u : Curve) : Curve :=
  ⟨fun s => ∫ r in (0:ℝ)..(s:ℝ), extendPath u r,
    (intervalIntegral.continuous_primitive ((ext_cont u).intervalIntegrable) 0).comp
      continuous_subtype_val⟩

private def volterraLinear : Curve →ₗ[ℝ] Curve where
  toFun := primitive
  map_add' u v := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_add ((ext_cont u).intervalIntegrable _ _)
      ((ext_cont v).intervalIntegrable _ _)
  map_smul' c u := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_smul c (extendPath u)

private def volterra : Curve →L[ℝ] Curve :=
  volterraLinear.mkContinuous 1 (fun u => by
    rw [one_mul]
    apply (ContinuousMap.norm_le (primitive u) (norm_nonneg _)).mpr
    intro s
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => u.norm_coe_le_norm _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by simp [abs_of_nonneg s.2.1,s.2.2])))

private def constantPath : PhysicalSpace →L[ℝ] Curve :=
  LinearMap.mkContinuous (⟨⟨ContinuousMap.const UnitTime,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
    PhysicalSpace →ₗ[ℝ] Curve) 1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr (fun _ => le_rfl))

private def orbitPath {Y : PhysicalSpace→PhysicalSpace} (F : GlobalFlow Y)
    (z : ℝ×PhysicalSpace) : Curve := ⟨fun s => F.atTime (s.val*z.1) z.2,
      (show Continuous (fun r => F.atTime r z.2) from
        continuous_iff_continuousAt.mpr fun r => (F.velocity z.2 r).continuousAt).comp
          (continuous_subtype_val.mul continuous_const)⟩

private theorem orbitPath_cont {Y : PhysicalSpace→PhysicalSpace} (F : GlobalFlow Y)
    (hf : Continuous (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2)) : Continuous (orbitPath F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp ((continuous_subtype_val.comp continuous_snd |>.mul (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst))

private theorem orbitPath_eq {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (F : GlobalFlow Y) (z : ℝ×PhysicalSpace) :
    orbitPath F z=constantPath z.2+z.1 • volterra (substitute Y sy.continuous (orbitPath F z)) := by
  ext s j
  let curve := fun r : ℝ => F.atTime (r*z.1) z.2
  let vel := fun r : ℝ => z.1 • Y (curve r)
  have d (r : ℝ) : HasDerivAt curve (vel r) r := by
    simpa only [curve,vel,one_mul] using (F.velocity z.2 (r*z.1)).scomp r ((hasDerivAt_id r).mul_const z.1)
  have cv : Continuous vel := continuous_const.smul (sy.continuous.comp
    (continuous_iff_continuousAt.mpr fun r => (d r).continuousAt))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=s.val)
    (fun r _ => d r) (cv.intervalIntegrable _ _)
  have same : (∫ r in (0:ℝ)..s.val, vel r)=z.1 • volterra (substitute Y sy.continuous (orbitPath F z)) s := by
    change _=z.1 • (∫ r in (0:ℝ)..s.val, extendPath (substitute Y sy.continuous (orbitPath F z)) r)
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le s.2.1] at hr
    have mem : r∈Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans s.2.2⟩
    change _=z.1 • Y (F.atTime ((Set.projIcc 0 1 zero_le_one r).val*z.1) z.2)
    rw [Set.projIcc_of_mem _ mem]
  rw [same] at h
  change _=F.atTime (s.val*z.1) z.2 - F.atTime (0*z.1) z.2 at h
  rw [zero_mul,F.zero] at h
  exact congrFun (show F.atTime (s.val*z.1) z.2=z.2+z.1 • volterra (substitute Y sy.continuous
    (orbitPath F z)) s from by rw [h]; abel) j

/-- The smooth inverse theorem on the fixed path interval identifies the
genuine flow jointly near (0,x). The subtraction at the constant path makes
the derivative of the path residual exactly the identity at that point. -/
theorem smooth_at_zero_of_substitution {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (subst_smooth : ContDiff ℝ ∞ (substitute Y sy.continuous)) (F : GlobalFlow Y)
    (cf : Continuous (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2)) (x : PhysicalSpace) :
    ContDiffAt ℝ ∞ (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2) (0,x) := by
  let K := fun u : Curve => volterra (substitute Y sy.continuous u)
  have sk : ContDiff ℝ ∞ K := subst_smooth.continuousLinearMap_comp volterra
  let b := constantPath x
  let base : ℝ×Curve := (0,b)
  let P := fun q : ℝ×Curve => (q.1,q.2-q.1 • (K q.2-K b))
  have sp : ContDiff ℝ ∞ P :=
    contDiff_fst.prodMk (contDiff_snd.sub (contDiff_fst.smul ((sk.comp contDiff_snd).sub contDiff_const)))
  have sd : ContDiff ℝ ∞ (fun q : ℝ×Curve => K q.2-K b) :=
    (sk.comp contDiff_snd).sub contDiff_const
  have dd := sd.differentiable (by simp) base
  have ds : HasFDerivAt (fun q : ℝ×Curve => q.1 • (K q.2-K b)) (0 : (ℝ×Curve) →L[ℝ] Curve) base := by
    have z : (ContinuousLinearMap.fst ℝ ℝ Curve).smulRight (0:Curve)=0 :=
      ContinuousLinearMap.ext (fun v => by simp [ContinuousLinearMap.smulRight_apply])
    simpa [base,z] using (hasFDerivAt_fst (𝕜:=ℝ) (p:=base)).smul dd.hasFDerivAt
  let idEquiv := ContinuousLinearEquiv.refl ℝ (ℝ×Curve)
  have dp : HasFDerivAt P (idEquiv : (ℝ×Curve) →L[ℝ] (ℝ×Curve)) base := by
    simpa only [sub_zero,ContinuousLinearMap.fst_prod_snd] using
      (hasFDerivAt_fst (𝕜:=ℝ) (p:=base)).prodMk (hasFDerivAt_snd.sub ds)
  let inv := sp.contDiffAt.localInverse (f':=idEquiv) dp (by simp)
  let actual := fun z : ℝ×PhysicalSpace => (z.1,orbitPath F z)
  let rhs := fun z : ℝ×PhysicalSpace => (z.1,constantPath z.2+z.1 • K b)
  have a0 : actual (0,x)=base := by
    refine Prod.ext rfl ?_
    apply ContinuousMap.ext
    intro s
    simp [actual,base,b,orbitPath,F.zero,constantPath]
  have fixeq (z : ℝ×PhysicalSpace) : P (actual z)=rhs z := by
    refine Prod.ext rfl ?_
    change orbitPath F z - z.1 • (K (orbitPath F z)-K b)=constantPath z.2+z.1 • K b
    rw [smul_sub]
    nth_rw 1 [orbitPath_eq sy F z]
    dsimp only [K]
    abel
  have sr : ContDiff ℝ ∞ rhs :=
    contDiff_fst.prodMk ((constantPath.contDiff.comp contDiff_snd).add (contDiff_fst.smul contDiff_const))
  have cr : Tendsto actual (𝓝 (0,x)) (𝓝 base) := by
    rw [← a0]
    exact (continuous_fst.prodMk (orbitPath_cont F cf)).continuousAt
  have germ : actual =ᶠ[𝓝 (0,x)] inv ∘ rhs := by
    have zi := (sp.contDiffAt.hasStrictFDerivAt' dp (by simp)).eventually_left_inverse
    filter_upwards [cr.eventually zi] with z hz
    rw [fixeq] at hz
    exact hz.symm
  have si : ContDiffAt ℝ ∞ inv (rhs (0,x)) := by
    rw [← fixeq, a0]
    exact sp.contDiffAt.to_localInverse dp (by simp)
  have sa : ContDiffAt ℝ ∞ actual (0,x) := (si.comp (0,x) sr.contDiffAt).congr_of_eventuallyEq germ
  let last : UnitTime := ⟨1,zero_le_one,le_rfl⟩
  have ev := (sa.snd.continuousLinearMap_comp (ContinuousMap.evalCLM ℝ last))
  simpa [last,actual,orbitPath,Function.comp_def] using ev

/-- Finite-order joint regularity near time zero propagates to all positive
and negative times. At each orbit point both the arrival and return short
steps are smooth at the required order. Their compositions give a clopen
set of regular times. No uniform time radius or global jet estimate is used. -/
theorem smooth_global_of_zero {Y : PhysicalSpace→PhysicalSpace} (F : GlobalFlow Y)
    (zero : ∀ x, ContDiffAt ℝ ∞ (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2) (0,x)) :
    ContDiff ℝ ∞ (fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2) := by
  let φ := fun z : ℝ×PhysicalSpace => F.atTime z.1 z.2
  have spatial (x : PhysicalSpace) (n : ℕ) (t : ℝ) : ContDiffAt ℝ n (F.atTime t) x := by
    let S := {r : ℝ | ContDiffAt ℝ n (F.atTime r) x}
    have step (r s : ℝ) (small : ContDiffAt ℝ n φ (r-s,F.atTime s x)) (hs : s∈S) : r∈S := by
      change ContDiffAt ℝ n (F.atTime s) x at hs
      have h := small.comp x ((contDiffAt_const (c:=r-s)).prodMk hs)
      change ContDiffAt ℝ n (F.atTime r) x
      simpa only [φ,Function.comp_def,F.add,sub_add_cancel] using h
    have locally (s : ℝ) : ∀ᶠ r in 𝓝 s, r∈S ↔ s∈S := by
      have near := ((zero (F.atTime s x)).of_le (m:=(n:WithTop ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
      have fwd : Tendsto (fun r : ℝ => (r-s,F.atTime s x)) (𝓝 s) (𝓝 (0,F.atTime s x)) := by
        simpa only [ContinuousAt,id_eq,sub_self] using ((continuousAt_id.sub continuousAt_const).prodMk
          (continuousAt_const (y:=F.atTime s x)) : ContinuousAt (fun r : ℝ => (r-s,F.atTime s x)) s)
      have back : Tendsto (fun r : ℝ => (s-r,F.atTime r x)) (𝓝 s) (𝓝 (0,F.atTime s x)) := by
        simpa only [ContinuousAt,id_eq,sub_self] using ((continuousAt_const.sub continuousAt_id).prodMk
          (F.velocity x s).continuousAt : ContinuousAt (fun r : ℝ => (s-r,F.atTime r x)) s)
      filter_upwards [fwd.eventually near,back.eventually near] with r h1 h2
      exact ⟨step s r h2,step r s h1⟩
    have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs => (locally s).mono fun _ h => h.mpr hs
    have hc : IsClosed S := isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun s hs =>
      (locally s).mono fun _ h hr => hs (h.mp hr)
    have hz : 0∈S := by
      change ContDiffAt ℝ n (F.atTime 0) x
      simpa only [funext F.zero] using (contDiffAt_id : ContDiffAt ℝ n id x)
    exact (show t∈S from (IsClopen.eq_univ ⟨hc,ho⟩ ⟨0,hz⟩).symm ▸ mem_univ t)
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have hs : ContDiffAt ℝ ∞ (F.atTime q.1) q.2 := contDiffAt_infty.mpr (fun n => spatial q.2 n q.1)
  have near : ContDiffAt ℝ ∞ (fun z : ℝ×PhysicalSpace => (z.1-q.1,F.atTime q.1 z.2)) q :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk (hs.comp q contDiffAt_snd)
  have h0 : ContDiffAt ℝ ∞ φ (q.1-q.1,F.atTime q.1 q.2) := by simpa using zero (F.atTime q.1 q.2)
  simpa only [φ,Function.comp_def,F.add,sub_add_cancel] using h0.comp q near

/-- The only analytic input here is smooth substitution on a fixed compact
path interval. All time and initial-data dependence is a conclusion. -/
theorem periodic_smooth_flow_of_substitution {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (py : CoverPeriodic Y) (subst_smooth : ContDiff ℝ ∞ (substitute Y sy.continuous)) :
    ∃ η : ℝ×PhysicalSpace→PhysicalSpace, QSR.MagneticFlow.SmoothFlow Y η := by
  obtain ⟨F,_L,cf,_⟩ := periodic_complete_flow sy py
  exact ⟨_,smooth_global_of_zero F (smooth_at_zero_of_substitution sy subst_smooth F cf),F.zero,F.velocity⟩

/-- Every smooth 2π-periodic Euclidean field has a complete autonomous
flow jointly smooth in physical time and all initial coordinates. -/
theorem periodic_smooth_flow {Y : PhysicalSpace→PhysicalSpace} (sy : ContDiff ℝ ∞ Y)
    (py : CoverPeriodic Y) :
    ∃ η : ℝ×PhysicalSpace→PhysicalSpace, QSR.MagneticFlow.SmoothFlow Y η :=
  periodic_smooth_flow_of_substitution sy py
    (QSR.Nemytskii.contDiff_compact_substitution (K:=UnitTime) sy)

#print axioms periodic_smooth_flow
#print axioms smooth_global_of_zero
#print axioms periodic_smooth_flow_of_substitution
#print axioms smooth_at_zero_of_substitution
#print axioms fderiv_periodic
#print axioms periodic_bounds
#print axioms periodic_complete_flow
end QSR.MagneticWiener.FlowExistence
