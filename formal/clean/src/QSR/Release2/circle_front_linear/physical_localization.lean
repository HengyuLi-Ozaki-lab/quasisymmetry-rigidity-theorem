import QSR.MagneticLocalization
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Compactly supported Euclidean fields built from the original Revision 4
flux. Both cutoffs are scalar functions of flux inside Ω, extended by zero.
The outer cutoff is identically one on a neighborhood of the inner support. -/
noncomputable section
namespace QSR.PhysicalLocalization
open QSR.Target QSR.LocalJet QSR.Current Matrix Set Filter Metric Function
open scoped Topology ContDiff

/-- Global compact fields, their pointwise identities, and agreement on a
neighborhood of the entire selected closed flux surface. -/
structure Localized (Ω : Set V) (B : Field) (ψ : Scalar) (s : ℝ) where
  outer : Scalar
  cutoff : Scalar
  B₀ : Field
  J₀ : Field
  Y : Field
  outerSmooth : ContDiff ℝ ∞ outer
  cutoffSmooth : ContDiff ℝ ∞ cutoff
  fieldSmooth : ContDiff ℝ ∞ B₀
  currentSmooth : ContDiff ℝ ∞ J₀
  generatorSmooth : ContDiff ℝ ∞ Y
  compactOuter : HasCompactSupport outer
  compactCutoff : HasCompactSupport cutoff
  compactField : HasCompactSupport B₀
  compactCurrent : HasCompactSupport J₀
  compactGenerator : HasCompactSupport Y
  insideOuter : tsupport outer ⊆ Ω
  insideCutoff : tsupport cutoff ⊆ Ω
  insideField : tsupport B₀ ⊆ Ω
  insideCurrent : tsupport J₀ ⊆ Ω
  insideGenerator : tsupport Y ⊆ Ω
  field_eq (x : V) : B₀ x=outer x • B x
  current_eq : J₀=current B₀
  generator_eq (x : V) : Y x=cutoff x • B₀ x
  field_div (x : V) : (fieldJet B₀ x).trace=0
  generator_div (x : V) : (fieldJet Y x).trace=0
  commute (x : V) : fderiv ℝ Y x (J₀ x)= fderiv ℝ J₀ x (Y x)
  first_integral (x : V) : fderiv ℝ cutoff x (Y x)=0
  core : ∃ U : Set V, IsOpen U ∧ {x∈closure Ω | ψ x=s} ⊆ U ∧ U ⊆ Ω ∧
    EqOn outer 1 U ∧ EqOn cutoff 1 U ∧ EqOn B₀ B U ∧ EqOn J₀ (current B) U ∧ EqOn Y B U

private def clipped (Ω : Set V) (ψ : Scalar) {s : ℝ} (g : ContDiffBump s) : Scalar :=
  Ω.indicator (fun x => g (ψ x))

private theorem clipped_inside {Ω : Set V} (ho : IsOpen Ω) {ψ : Scalar} {s : ℝ} (g : ContDiffBump s)
    {x : V} (hx : x∈Ω) : clipped Ω ψ g =ᶠ[𝓝 x] (fun y => g (ψ y)) := by
  filter_upwards [ho.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

private theorem clipped_off {Ω : Set V} (ho : IsOpen Ω) {ψ : Scalar} (smooth : SmoothNear (closure Ω) ψ)
    {s c : ℝ} (wall : ∀ x∈frontier Ω, ψ x=c) (g : ContDiffBump s) (away : g.rOut<dist c s)
    {x : V} (hx : x∉Ω) : clipped Ω ψ g =ᶠ[𝓝 x] 0 := by
  by_cases cl : x∈closure Ω
  · have fx : x∈frontier Ω := ⟨cl,by rwa [ho.interior_eq]⟩
    have sep : g.rOut < dist (ψ x) s := wall x fx ▸ away
    have nb := continuousAt_const.eventually_lt ((smoothAt_of_near smooth cl).continuousAt.dist continuousAt_const) sep
    filter_upwards [nb] with y hy
    by_cases h : y∈Ω
    · simpa only [clipped,indicator_of_mem h,Pi.zero_apply] using g.zero_of_le_dist hy.le
    · exact indicator_of_not_mem h _
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds cl] with y hy
    exact indicator_of_not_mem (fun h => hy (subset_closure h)) _

private theorem jet_congr {X Z : Field} {x : V} (h : X =ᶠ[𝓝 x] Z) : fieldJet X x=fieldJet Z x := by
  unfold fieldJet; rw [h.fderiv_eq]

private theorem current_congr {X Z : Field} {x : V} (h : X =ᶠ[𝓝 x] Z) : current X =ᶠ[𝓝 x] current Z :=
  h.eventuallyEq_nhds.mono fun _ hy => congrArg curl (jet_congr hy)

private theorem current_zero : current (0 : Field)=0 := by
  funext x
  simp [current,fieldJet,curl,funext_iff,Fin.forall_fin_succ]

private theorem zero_div {X : Field} {x : V} (h : X =ᶠ[𝓝 x] 0) : (fieldJet X x).trace=0 := by
  simp [jet_congr h,fieldJet,Matrix.trace,Fin.sum_univ_three]

private theorem supported {F : Type*} [Zero F] {Ω : Set V} {a : V→F}
    (ho : Domain Ω) (off : ∀ x∉Ω, a=ᶠ[𝓝 x] 0) : HasCompactSupport a ∧ tsupport a⊆Ω := by
  have sub : tsupport a ⊆ Ω := by
    intro x hx
    by_contra no
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (off x no)) hx
  have comp : IsCompact (closure Ω) := ho.bounded.isCompact_closure
  exact ⟨comp.of_isClosed_subset isClosed_closure (sub.trans subset_closure),sub⟩

/-- Construct both cutoffs from the physical flux on Ω; the argument even
works at a critical level, provided its value differs from the wall value. -/
theorem localize_closed_level {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    {s c : ℝ} (wall : ∀ x∈frontier Ω, ψ x=c) (different : s≠c) : Nonempty (Localized Ω B ψ s) := by
  classical
  let r := dist c s / 8
  have rd : 0<dist c s := dist_pos.mpr different.symm
  have rp : 0<r := by dsimp [r]; positivity
  let inner : ContDiffBump s := ⟨r,2*r,rp,by linarith⟩
  let outer : ContDiffBump s := ⟨3*r,4*r,by linarith,by linarith⟩
  have oa : outer.rOut < dist c s := by dsimp [outer,r]; linarith
  have ia : inner.rOut < dist c s := by dsimp [inner,r]; linarith
  let χ := clipped Ω ψ outer
  let f := clipped Ω ψ inner
  let B₀ : Field := fun y => χ y • B y
  let Y : Field := fun y => f y • B₀ y
  have co {x} (hx : x∉Ω) : χ=ᶠ[𝓝 x] 0 := clipped_off ho.isOpen flux.smoothFlux wall outer oa hx
  have fo {x} (hx : x∉Ω) : f=ᶠ[𝓝 x] 0 := clipped_off ho.isOpen flux.smoothFlux wall inner ia hx
  have bi (x) (hx : x∈Ω) : B₀=ᶠ[𝓝 x] (fun y => outer (ψ y) • B y) :=
    (clipped_inside (ψ:=ψ) ho.isOpen outer hx).mono fun _ h => by simp only [B₀,χ,h]
  have bo (x) (hx : x∉Ω) : B₀=ᶠ[𝓝 x] 0 := (co hx).mono fun y h => by simp [B₀,h]
  have yo (x) (hx : x∉Ω) : Y=ᶠ[𝓝 x] 0 := (fo hx).mono fun y h => by simp [Y,h]
  have jo (x) (hx : x∉Ω) : current B₀=ᶠ[𝓝 x] 0 := by simpa only [current_zero] using current_congr (bo x hx)
  have cb := fun (x : V) (hx : x∈Ω) => smoothAt_of_near he.smoothB (subset_closure hx)
  have cf := fun (x : V) (hx : x∈Ω) => smoothAt_of_near flux.smoothFlux (subset_closure hx)
  have smoothC (g : ContDiffBump s) (aw : g.rOut<dist c s) : ContDiff ℝ ∞ (clipped Ω ψ g) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x∈Ω
    · exact (g.contDiffAt.comp x (cf x h)).congr_of_eventuallyEq (clipped_inside (ψ:=ψ) ho.isOpen g h)
    · exact contDiffAt_const.congr_of_eventuallyEq (clipped_off ho.isOpen flux.smoothFlux wall g aw h)
  have smoothB : ContDiff ℝ ∞ B₀ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x∈Ω
    · exact (((smoothC outer oa).contDiffAt).smul (cb x h))
    · exact contDiffAt_const.congr_of_eventuallyEq (bo x h)
  have sY : ContDiff ℝ ∞ Y := (smoothC inner ia).smul smoothB
  have divB (x) : (fieldJet B₀ x).trace=0 := by
    by_cases h : x∈Ω
    · rw [jet_congr (bi x h)]
      exact (flux_scaled_transport ho he flux h outer (outer.contDiffAt.differentiableAt (n:=∞) (by simp))).1
    · exact zero_div (bo x h)
  have nested : inner.rOut < outer.rIn := by dsimp [inner,outer]; linarith
  have rigidity (x : V) : (fieldJet Y x).trace=0 ∧
      fderiv ℝ Y x (current B₀ x)=fderiv ℝ (current B₀) x (Y x) ∧ fderiv ℝ f x (Y x)=0 := by
    by_cases hy : f=ᶠ[𝓝 x] 0
    · have yz : Y=ᶠ[𝓝 x] 0 := hy.mono fun _ h => by simp [Y,h]
      refine ⟨zero_div yz,?_,?_⟩
      · simp [yz.fderiv_eq, yz.self_of_nhds]
      · simp [yz.self_of_nhds]
    have hx : x∈Ω := by_contra fun no => hy (fo no)
    have hψ := (cf x hx).continuousAt
    have near : dist (ψ x) s ≤ inner.rOut := by
      by_contra! no
      have nbr := continuousAt_const.eventually_lt (hψ.dist continuousAt_const) no
      apply hy
      filter_upwards [clipped_inside (ψ:=ψ) ho.isOpen inner hx,nbr] with y dy ds
      exact dy.trans (inner.zero_of_le_dist ds.le)
    have band : ψ x∈ball s outer.rIn := near.trans_lt nested
    have ο : χ =ᶠ[𝓝 x] 1 := (clipped_inside (ψ:=ψ) ho.isOpen outer hx).trans
      ((outer.eventuallyEq_one_of_mem_ball band).comp_tendsto hψ)
    have gb : B₀=ᶠ[𝓝 x] B := ο.mono fun y h => by simp [B₀,h]
    have gj := current_congr gb
    have fi : f =ᶠ[𝓝 x] (inner ∘ ψ) := clipped_inside (ψ:=ψ) ho.isOpen inner hx
    have gy : Y=ᶠ[𝓝 x] (fun y => inner (ψ y) • B y) := by
      filter_upwards [fi,gb] with y h₁ h₂
      exact congrArg₂ HSMul.hSMul h₁ h₂
    have diff := inner.contDiffAt.differentiableAt (n:=∞) (by simp : 1≤(∞ : WithTop ℕ∞)) (x:=ψ x)
    have eqs := flux_scaled_transport ho he flux hx inner diff
    refine ⟨by rw [jet_congr gy]; exact eqs.1,?_,?_⟩
    · rw [gy.fderiv_eq,gj.self_of_nhds,gj.fderiv_eq,gy.self_of_nhds]
      exact eqs.2
    · rw [fi.fderiv_eq,gy.self_of_nhds,fderiv_comp x diff ((cf x hx).differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply,map_smul,←eval_grad,flux.fieldTangent x hx,smul_zero,map_zero]
  obtain ⟨cc,sc⟩ := supported ho (fun _ hx => co hx)
  obtain ⟨cf',sf⟩ := supported ho (fun _ hx => fo hx)
  obtain ⟨cb',sb⟩ := supported ho bo
  obtain ⟨cj,sj⟩ := supported ho jo
  obtain ⟨cy,sy⟩ := supported ho yo
  refine ⟨⟨χ,f,B₀,current B₀,Y,smoothC outer oa,smoothC inner ia,smoothB,
    contDiff_iff_contDiffAt.mpr (fun x => current_smoothAt (smoothB.contDiffAt (x:=x))),sY,
    cc,cf',cb',cj,cy,sc,sf,sb,sj,sy,fun _ => rfl,rfl,fun _ => rfl,
    divB,fun x => (rigidity x).1,fun x => (rigidity x).2.1,fun x => (rigidity x).2.2,?_⟩⟩
  let U := Ω ∩ ψ ⁻¹' ball s r
  have hc : ContinuousOn ψ Ω := fun x hx => (cf x hx).continuousAt.continuousWithinAt
  have op : IsOpen U := ContinuousOn.isOpen_inter_preimage hc ho.isOpen isOpen_ball
  have ones (x : V) (hx : x∈U) : χ x=1 ∧ f x=1 := by
    have a : ψ x ∈ closedBall s outer.rIn := mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans (by dsimp [outer];linarith))
    have b : ψ x ∈ closedBall s inner.rIn := mem_closedBall.mpr (mem_ball.mp hx.2).le
    exact ⟨(clipped_inside (ψ:=ψ) ho.isOpen outer hx.1).self_of_nhds.trans (outer.one_of_mem_closedBall a),
      (clipped_inside (ψ:=ψ) ho.isOpen inner hx.1).self_of_nhds.trans (inner.one_of_mem_closedBall b)⟩
  have Bb : EqOn B₀ B U := fun x hx => by simp [B₀,(ones x hx).1]
  refine ⟨U,op,?_,inter_subset_left,fun x hx => (ones x hx).1,fun x hx => (ones x hx).2,Bb,?_,?_⟩
  · intro x hx
    have inside : x∈Ω := by
      apply Classical.byContradiction
      intro no
      exact different (hx.2.symm.trans (wall x ⟨hx.1,fun h => no (interior_subset h)⟩))
    exact ⟨inside,hx.2 ▸ mem_ball_self rp⟩
  · intro x hx
    exact (current_congr (Filter.mem_of_superset (op.mem_nhds hx) Bb)).self_of_nhds
  · intro x hx; simp [Y,(ones x hx).2,Bb hx]

/-- Canonical form: only exclusion of the level from the physical wall is
supplied. The wall constant is obtained from the original Flux structure. -/
theorem localize_nonwall_level {Ω : Set V} {B : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    (s : ℝ) (nonwall : ∀ x∈frontier Ω, ψ x≠s) : Nonempty (Localized Ω B ψ s) := by
  obtain ⟨c,wall⟩ := flux.boundaryConstant
  have properDomain : Ω≠univ := fun eq => NormedSpace.unbounded_univ ℝ V (eq ▸ ho.bounded)
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr ⟨ho.isConnected.nonempty,properDomain⟩
  exact localize_closed_level ho he flux wall (fun eq => nonwall x hx ((wall x hx).trans eq.symm))

end QSR.PhysicalLocalization
