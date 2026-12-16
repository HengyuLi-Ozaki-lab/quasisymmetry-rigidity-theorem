import QSR.TokamakProjectedJets
import QSR.TokamakOpenSection
import QSR.TokamakAxisRepresentatives

/-! The circular-axis theorems for the original Euclidean fields. Smooth
inputs give all-order flatness on the whole axis. With interior analytic B,
the specified rotation is a strong-QS Killing output on the original closure. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.TokamakTaylor QSR.CircleElimination
open Set Filter Function Metric Matrix
open scoped Topology ContDiff

private theorem tokamak_unscale_commutator {a o : V} {c : ℝ} (hc : c ≠ 0) {ref : Field} {x : V}
    (h : variation (K (c • a) o) ref =ᶠ[𝓝 x] 0) : variation (K a o) ref =ᶠ[𝓝 x] 0 := by
  have deriv (b y : V) : fderiv ℝ (K b o) y = crossCLM b :=
    ((crossCLM b).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  filter_upwards [h] with y hy
  have eqn : variation (K (c • a) o) ref y = c • variation (K a o) ref y := by
    simp only [variation,deriv,K,LinearMap.map_smul₂,map_smul,smul_sub]
    change fderiv ℝ ref y (c • (a ×₃ (y-o))) - c • (a ×₃ ref y) = _
    rw [map_smul]
    rfl
  exact (smul_eq_zero.mp (eqn.symm.trans hy)).resolve_left hc

/-- All Cartesian iterated derivatives of the commutator with the prescribed
rotation vanish at every point of the circular magnetic axis of a smooth
Revision 4 input. No auxiliary chart or tensor identities are assumed. -/
theorem strongQS_circle_axis_flat_rotation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) :
    ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ n : ℕ, iteratedFDeriv ℝ n (variation (K a o) B) x = 0 := by
  obtain ⟨I,r,T,H,l,F,hr,ht,endT,_,ln,turn,patch,fs,asmooth,axis,loop,bs,tensors,atAxis⟩ :=
    strongQS_circle_actual_average ho he hq an rp circle
  let b := l • a
  let speed := tokamakAngularSpeed b
  let R := Real.sqrt R₂
  let A := tokamakFlowAverage T (tokamakTurnEquiv b) o F
  let m := tokamakFlowMean T (tokamakTurnEquiv b) o F
  let P := fun w : Plane => tokamakPhysicalNormal b o R₂ (A (0,w))
  let E := tokamakPeriodicFlow ht F
  let b₀ := generatorChartMagnetic F B
  have bn : b ≠ 0 := smul_ne_zero ln an
  have speedPos : 0 < speed := tokamak_angular_speed_pos bn
  have rPos : 0 < R := Real.sqrt_pos.mpr rp
  have d0 := mem_ball_self (x := (0:Plane)) hr
  have crit0 : F (0,0) ∈ {x ∈ closure Ω | grad ψ x=0} :=
    axis ▸ mem_image_of_mem _ patch.zeroMem
  have cir := (circle _).mp crit0
  have sA₀ (w : Plane) (hw : w ∈ ball (0:Plane) r) : ContDiffAt ℝ ∞ A (0,w) :=
    asmooth.contDiffAt ((patch.timeOpen.prod isOpen_ball).mem_nhds ⟨patch.zeroMem,hw⟩)
  obtain ⟨at0,_,G₀,mark₀,sg₀,_,right₀,_⟩ := atAxis 0 patch.zeroMem
  have onto : Surjective (fderiv ℝ A (0,0)) := by
    have da := ((sA₀ 0 d0).differentiableAt (by simp)).hasFDerivAt
    have di := (sg₀.differentiableAt (by simp)).hasFDerivAt
    have ag : A ∘ G₀ =ᶠ[𝓝 (A (0,0))] id := right₀
    have atG : HasFDerivAt A (fderiv ℝ A (0,0)) (G₀ (A (0,0))) := mark₀.symm ▸ da
    have e := ((atG.comp (A (0,0)) di).congr_of_eventuallyEq ag.symm).unique (hasFDerivAt_id (A (0,0)))
    exact fun v => ⟨fderiv ℝ G₀ (A (0,0)) v,DFunLike.congr_fun e v⟩
  have orth : b ⬝ᵥ (A (0,0)-o) = 0 := by
    change (l • a) ⬝ᵥ (A (0,0)-o) = 0
    rw [show A (0,0) = F (0,0) from at0,smul_dotProduct,cir.1,smul_zero]
  have rad : (A (0,0)-o) ⬝ᵥ (A (0,0)-o) = R₂ := by rw [show A (0,0) = F (0,0) from at0,cir.2]
  obtain ⟨frame,S,ρ,hρ,angular,_,phase0,P0,S0,sectionData⟩ :=
    tokamak_open_section (F := F) (T := T) bn rp hr sA₀ onto orth rad
  let D := ball (0:Plane) ρ
  let δ := frame.phase m
  let C := tokamakToLabels speed δ S
  let J := E ∘ C
  let X := frame.displacement o R J
  let v := tokamakLiftVelocity speed δ P S b₀
  have dc : (0:Plane) ∈ D := mem_ball_self hρ
  have ok : IsOpen D := isOpen_ball
  have maps : MapsTo S D (ball 0 r) := fun _ hy => (sectionData _ hy).1
  have ss (p : Plane) (hp : p ∈ D) : ContDiffAt ℝ ∞ S p := (sectionData _ hp).2.1
  have sp (p : Plane) (hp : p ∈ D) : ContDiffAt ℝ ∞ P (S p) := (sectionData _ hp).2.2.1
  have sd (p : Plane) (hp : p ∈ D) : ContDiffAt ℝ ∞ δ (S p) := (sectionData _ hp).2.2.2.1
  have right (p : Plane) (hp : p ∈ D) : P (S p) = p := (sectionData _ hp).2.2.2.2.1
  have left (p : Plane) (hp : p ∈ D) : S ∘ P =ᶠ[𝓝 (S p)] id := (sectionData _ hp).2.2.2.2.2.1
  have radius (p : Plane) (hp : p ∈ D) : R+p.1 ≠ 0 := (sectionData _ hp).2.2.2.2.2.2.1.ne'
  have phase (q : Cyl) (hq : q.2 ∈ D) : A (C q) = frame.cylinder o R q :=
    ((sectionData _ hq).2.2.2.2.2.2.2 q.1).symm
  have left0 : S ∘ P =ᶠ[𝓝 0] id := by simpa only [S0] using left 0 dc
  have right0 : P ∘ S =ᶠ[𝓝 0] id := Filter.mem_of_superset (ok.mem_nhds dc) right
  have ssD : ContDiffOn ℝ ∞ S D := fun p hp => (ss p hp).contDiffWithinAt
  have su (y : V) (hy : y∈Ω) : ContDiffAt ℝ 1 u y := (smoothAt_of_near hq.smoothU (subset_closure hy)).of_le (by simp)
  have global := tokamak_periodic_flow_tensors patch fs su ht endT loop tensors
  have aGlobal := tokamak_periodic_chart_smooth isOpen_ball patch.timeOpen ht
    (patch.timeConvex.ordConnected.out patch.zeroMem endT) (tokamak_average_time_periodic turn o F) asmooth
  have eFirst (t : ℝ) := tokamak_periodic_average_center_first_jet patch fs su ht endT loop turn o d0
    (fun j hj => ⟨(atAxis j hj).1,(atAxis j hj).2.1⟩) t
  have data := tokamak_displacement_data patch fs su ht endT loop turn frame speedPos.ne' angular ok dc S0
    maps ssD sd aGlobal eFirst phase
  obtain ⟨ref⟩ := tokamak_normal_reference_from_flow ho he hq patch d0 crit0.2
    (fun q h => (tensors q h).1) (fun q h => (tensors q h).2.2.1) bs speedPos.ne' rPos ok dc maps
    P0 S0 sp ssD sd left0 right0
  have es (t : ℝ) (p : Plane) (hp : p ∈ D) : DifferentiableAt ℝ E (t,S p) :=
    (global.smooth.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial,maps hp⟩)).differentiableAt (by simp)
  have physical := tokamak_relabel_volume_covector (B := B) speedPos.ne' b₀ es ss
    (fun p hp => (sp p hp).differentiableAt (by simp)) sd left right
    (fun t p hp => global.volume (t,S p) (maps hp)) (fun t p hp => global.covector (t,S p) (maps hp))
    (fun t p hp => global.push (t,S p) (maps hp))
  have jets := tokamak_projected_flow_full_jets ok dc rPos.ne' (mul_ne_zero speedPos.ne' ht.ne')
    radius frame o v data ref physical
  intro x hx critical
  obtain ⟨s,_,si,point,agree⟩ := tokamak_circle_axis_representatives ho he hq an rp circle patch fs d0 ht endT
    (fun q h => (tensors q h).1) axis loop x hx critical
  obtain ⟨mark,_,G,gmark,sg,_,ag,_,_,sref,push,comm⟩ := atAxis s si
  have ax : A (s,0) = x := mark.trans point
  let coord := tokamakToCylinder speed δ P ∘ G
  let y := A (s,0)
  have pZero : P 0 = 0 := P0
  have gm : G y = (s,0) := gmark
  have wm : (G y).2 = 0 := congrArg Prod.snd gm
  have pSm : ContDiffAt ℝ ∞ P 0 := by simpa only [S0] using sp 0 dc
  have dSm : ContDiffAt ℝ ∞ δ 0 := by simpa only [S0] using sd 0 dc
  have markC : coord y = (speed*s,(0,0)) := by
    change tokamakToCylinder speed δ P (G y) = _
    rw [gm]
    change (speed*s+δ 0,P 0) = _
    rw [show δ 0=0 from phase0,pZero,add_zero]
    rfl
  have hc : ContDiffAt ℝ ∞ coord y :=
    (tokamak_toCylinder_smooth (s := speed) (q := G y) (wm.symm ▸ pSm) (wm.symm ▸ dSm)).comp y sg
  have hX := data.smooth.contDiffAt ((isOpen_univ.prod ok).mem_nhds
    (show coord y ∈ (univ : Set ℝ) ×ˢ D from markC ▸ ⟨trivial,dc⟩))
  have actualDisp := tokamak_displacement_reconstruction frame speedPos.ne' sg.continuousAt
    (show E =ᶠ[𝓝 (G y)] F from gm.symm ▸ agree) (show A ∘ G =ᶠ[𝓝 y] id from ag)
    (show S ∘ P =ᶠ[𝓝 (G y).2] id from wm.symm ▸ left0) ok
    (show P (G y).2 ∈ D from by rw [wm,pZero]; exact dc)
    (wm.symm ▸ pSm.continuousAt) phase
  obtain ⟨hcH,jet⟩ := tokamak_cylindrical_chart_identity_jet (r := fun q => (X q).1)
    (f := fun q => (X q).2.1) (z := fun q => (X q).2.2) hc frame.reconstruct_smooth.contDiffAt
    hX.fst hX.snd.fst hX.snd.snd (fun n => markC ▸ (jets (speed*s) n).1)
    (fun n => markC ▸ (jets (speed*s) n).2.1) (fun n => markC ▸ (jets (speed*s) n).2.2) actualDisp
  have hB : ContDiffAt ℝ ∞ B y := smoothAt_of_near he.smoothB (show A (s,0) ∈ closure Ω from ax.symm ▸ hx)
  have fields := tokamak_pushforward_field_jet hcH hB sref jet push
  have flat := tokamak_reference_jet_flat_rotation hB sref fields (tokamak_unscale_commutator ln comm)
  rw [← ax]
  exact flat

/-- Target T0. Only the interior magnetic field is required to be analytic;
the pressure and both input witnesses retain the smooth Revision 4 hypotheses. -/
theorem analytic_strongQS_circle_killing_output {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = R₂) (analytic : AnalyticOnNhd ℝ B Ω) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ y ∈ closure Ω, K a o y = c • u y) ∧
      StrongQS Ω B p (fun y => c * ψ y) (K a o) ∧ Killing Ω (K a o) := by
  obtain ⟨γ,_,inside,critical,_⟩ := hq.flux.axis
  have hx := inside (mem_range_self 0)
  have hcrit := (critical _ (subset_closure hx)).mpr (mem_range_self 0)
  have flat := strongQS_circle_axis_flat_rotation ho he hq an rp circle _ (subset_closure hx) hcrit
  have all := analytic_rotation_flat_on_closure ho he analytic hx flat
  apply analytic_commuting_rotation_scaled_output ho he hq analytic an
  intro y hy
  have dK : fderiv ℝ (K a o) y = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  have van : fderiv ℝ B y (K a o y) - fderiv ℝ (K a o) y (B y) = 0 := all (subset_closure hy)
  rw [dK] at van
  exact sub_eq_zero.mp van

#print axioms strongQS_circle_axis_flat_rotation
#print axioms analytic_strongQS_circle_killing_output
end QSR.Target
