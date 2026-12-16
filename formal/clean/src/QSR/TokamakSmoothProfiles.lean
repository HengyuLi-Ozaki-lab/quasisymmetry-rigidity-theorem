import QSR.TokamakFlowTube
import QSR.RotationCurl
import QSR.AxisPressure

/-! Smooth pressure and parallel-current profiles on the actual common magnetic label disk. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport QSR.Current
open QSR.VacuumRank QSR.RotationCurl QSR.RotationVariation Matrix Set Filter Function Metric
open scoped ContDiff Topology

/-- The observation coordinates are translated so that the entire central orbit has label zero. -/
def tokamakMagneticObservations (B : Field) (H : ℝ) (y : V) : Plane :=
  (strength B y - H,alongB B y)

/-- The denominator of the pressure elimination written in the actual label coordinates. -/
def tokamakProfileDenominator (P : Plane → ℝ) (H : ℝ) (w : Plane) : ℝ :=
  denominator (fderiv ℝ P w (1,0)) (fderiv ℝ P w (0,1)) w.2 (H+w.1)

private theorem ratio_smooth {Ω : Set V} {B : Field} {p : Scalar} (he : Equilibrium Ω B p)
    {x : V} (hx : x ∈ closure Ω) : ContDiffAt ℝ ∞ (currentRatio B) x := by
  have sb := smoothAt_of_near he.smoothB hx
  exact ((dotCLM.contDiff.contDiffAt.comp x (current_smoothAt sb)).clm_apply sb).div
    (data_smooth sb).1 (dotProduct_self_eq_zero.not.mpr (he.nonzero x hx))

/-- Both physical fields descend to the section, without differentiating the given
single-variable pressure representative of the magnetic flux. -/
theorem strongQS_generator_flow_profiles {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {I : Set ℝ} {D : Set Plane} {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F)
    {t : ℝ} (ht : t ∈ I) {w : Plane} (hw : w ∈ D) :
    p (F (t,w)) = p (F (0,w)) ∧ currentRatio B (F (t,w)) = currentRatio B (F (0,w)) := by
  let path := fun s : ℝ => F (s,w)
  have pathD s (hs : s ∈ I) : HasDerivAt path (u (path s)) s := by
    rw [show u (path s) = _ from (patch.velocity (s,w) ⟨hs,hw⟩).symm]
    exact ((patch.regular _ ⟨hs,hw⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s w))
  have constancy (h : ℝ → ℝ) (dh : ∀ s ∈ I, HasDerivAt h 0 s) : h t = h 0 := by
    have bound := patch.timeConvex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
      (fun s hs => (dh s hs).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) patch.zeroMem ht
    simpa [← dist_eq_norm] using bound
  have flux : ψ (path t) = ψ (path 0) := by
    apply constancy (ψ ∘ path)
    intro s hs
    have inside := patch.inside (s,w) ⟨hs,hw⟩
    have dψ := (smoothAt_of_near hq.flux.smoothFlux (subset_closure inside)).differentiableAt (by simp)
    have vanish : fderiv ℝ ψ (path s) (u (path s)) = 0 := by
      rw [← eval_grad,← hq.crossEq _ inside,dot_cross_self]
    exact vanish ▸ dψ.hasFDerivAt.comp_hasDerivAt s (pathD s hs)
  obtain ⟨profile,pr⟩ := hq.flux.pressureProfile
  refine ⟨(pr _ (subset_closure (patch.inside _ ⟨ht,hw⟩))).trans
    ((congrArg profile flux).trans (pr _ (subset_closure (patch.inside _ ⟨patch.zeroMem,hw⟩))).symm),?_⟩
  have num : current B (path t) ⬝ᵥ B (path t) = current B (path 0) ⬝ᵥ B (path 0) := by
    apply constancy (fun s => current B (path s) ⬝ᵥ B (path s))
    intro s hs
    let x := path s
    have inside : x ∈ Ω := patch.inside _ ⟨hs,hw⟩
    have sb := smoothAt_of_near he.smoothB (subset_closure inside)
    have db := sb.differentiableAt (by simp)
    have dj := (current_smoothAt sb).differentiableAt (by simp)
    have cov : PreservesAt B u x := by
      refine ⟨db,(smoothAt_of_near hq.smoothU (subset_closure inside)).differentiableAt (by simp),
        sub_eq_zero.mp (interior_identities ho he hq inside).2.1,?_⟩
      rw [show (fun z => B z ⬝ᵥ u z) = (fun z => u z ⬝ᵥ B z) by funext z; exact dotProduct_comm ..]
      exact hq.covectorEq _ inside
    have zero : current B x ⬝ᵥ fderiv ℝ B x (u x) + fderiv ℝ (current B) x (u x) ⬝ᵥ B x = 0 := by
      rw [(interior_current_commutators ho he hq inside).1,(preservation_values cov).1,
        dotProduct_neg,dotProduct_mulVec,eval_fieldJet,neg_add_cancel]
    have dj' : HasDerivAt (fun t => current B (path t)) (fderiv ℝ (current B) x (u x)) s :=
      dj.hasFDerivAt.comp_hasDerivAt (f := path) s (pathD s hs)
    have db' : HasDerivAt (fun t => B (path t)) (fderiv ℝ B x (u x)) s :=
      db.hasFDerivAt.comp_hasDerivAt (f := path) s (pathD s hs)
    exact zero ▸ dotCLM.hasDerivAt_of_bilinear dj' db'
  exact congrArg₂ (· / ·) num (strongQS_generator_flow_observations ho he hq patch ht hw).1

/-- One pair of smooth two-variable profiles works around every point of the entire
axis. Both functions are the original fields evaluated on the same initial section.
The full pressure differential vanishes at the central label. -/
theorem strongQS_axis_smooth_profiles {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (H r : ℝ) (P L : Plane → ℝ), 0 < H ∧ 0 < r ∧ fderiv ℝ P 0 = 0 ∧
      (∀ w ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ P w ∧ ContDiffAt ℝ ∞ L w ∧
        0 < tokamakProfileDenominator P H w) ∧
      ∀ x ∈ closure Ω, grad ψ x = 0 →
        tokamakMagneticObservations B H x = 0 ∧ ∀ᶠ y in 𝓝 x,
          y ∈ Ω ∧ tokamakMagneticObservations B H y ∈ ball (0:Plane) r ∧
          p y = P (tokamakMagneticObservations B H y) ∧
          currentRatio B y = L (tokamakMagneticObservations B H y) := by
  obtain ⟨I,r,T,H,F,rp,_,_,hp,patch,sm,obs,axis,_,localChart⟩ :=
    strongQS_axis_regular_periodic_flow_tube ho he hq
  let D := ball (0:Plane) r
  let N := tokamakMagneticObservations B H
  let sec := fun w : Plane => F (0,w)
  let P := p ∘ sec
  let L := currentRatio B ∘ sec
  have d₀ : 0 ∈ D := mem_ball_self rp
  have ins w (hw : w ∈ D) : sec w ∈ closure Ω := subset_closure (patch.inside (0,w) ⟨patch.zeroMem,hw⟩)
  have sc w (hw : w ∈ D) : ContDiffAt ℝ ∞ sec w := by
    have secAt := sm.contDiffAt ((patch.timeOpen.prod patch.labelsOpen).mem_nhds
      (show ((0:ℝ),w) ∈ I ×ˢ D from ⟨patch.zeroMem,hw⟩))
    exact secAt.comp w (contDiffAt_const.prodMk contDiffAt_id)
  have ps w (hw : w ∈ D) : ContDiffAt ℝ ∞ P w := (smoothAt_of_near he.smoothP (ins w hw)).comp w (sc w hw)
  have ls w (hw : w ∈ D) : ContDiffAt ℝ ∞ L w := (ratio_smooth he (ins w hw)).comp w (sc w hw)
  have critical : sec 0 ∈ {x ∈ closure Ω | grad ψ x = 0} :=
    axis ▸ mem_image_of_mem (fun t : ℝ => F (t,0)) patch.zeroMem
  have g0 := axis_pressure_gradient_zero ho he.smoothP hq.flux critical.1 critical.2
  have dp : fderiv ℝ p (sec 0) = 0 := by
    ext1 v
    rw [← eval_grad,g0,dotProduct_zero,ContinuousLinearMap.zero_apply]
  have zero : fderiv ℝ P 0 = 0 := by
    change fderiv ℝ (p ∘ sec) 0 = 0
    rw [fderiv_comp 0 ((smoothAt_of_near he.smoothP critical.1).differentiableAt (by simp))
      ((sc 0 d₀).differentiableAt (by simp)),dp,ContinuousLinearMap.zero_comp]
  have dn : ContinuousAt (tokamakProfileDenominator P H) 0 := by
    let lin := fderiv ℝ P
    have cl : ContinuousAt lin 0 := ((ps 0 d₀).fderiv_right (m := ∞) (by simp)).continuousAt
    have c₁ : ContinuousAt (fun w => lin w (1,0)) 0 := (ContinuousLinearMap.apply ℝ ℝ _).continuous.continuousAt.comp cl
    have c₂ : ContinuousAt (fun w => lin w (0,1)) 0 := (ContinuousLinearMap.apply ℝ ℝ _).continuous.continuousAt.comp cl
    have hz : H + (0:Plane).1 ≠ 0 := by simpa using hp.ne'
    exact (continuousAt_const.add (continuousAt_const.mul c₁)).add
      ((c₂.mul continuousAt_snd).div (continuousAt_const.add continuousAt_fst) hz)
  have dpos : 0 < tokamakProfileDenominator P H 0 := by
    simp [tokamakProfileDenominator,denominator,zero]
  have good : ∀ᶠ w in 𝓝 (0:Plane), w ∈ D ∧ 0 < tokamakProfileDenominator P H w :=
    Filter.Eventually.and (ball_mem_nhds (0:Plane) rp) (dn (Ioi_mem_nhds dpos))
  obtain ⟨ρ,hρ,small⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨H,ρ,P,L,hp,hρ,zero,fun w hw => ⟨ps w (small hw).1,ls w (small hw).1,(small hw).2⟩,?_⟩
  intro x hx crit
  obtain ⟨t,ht,atx⟩ := axis ▸ (show x ∈ {y ∈ closure Ω | grad ψ y = 0} from ⟨hx,crit⟩)
  let q : Cyl := (t,0)
  have mq : q ∈ I ×ˢ D := ⟨ht,d₀⟩
  have mark : F q = x := atx
  have n₀ : N x = 0 := mark ▸ obs q mq
  refine ⟨n₀,?_⟩
  obtain ⟨_,e,eF,src,_⟩ := localChart q mq
  have shrunk : I ×ˢ ball (0:Plane) ρ ∈ 𝓝 q :=
    (patch.timeOpen.prod isOpen_ball).mem_nhds ⟨ht,mem_ball_self hρ⟩
  have equalN : (𝓝 q).map F = 𝓝 x := by rw [← mark,← eF]; exact e.map_nhds_eq src
  rw [← equalN]
  apply eventually_map.mpr
  filter_upwards [shrunk] with z hz
  have zs : z ∈ I ×ˢ D := ⟨hz.1,(small hz.2).1⟩
  have nl : N (F z) = z.2 := obs z zs
  obtain ⟨pr,lr⟩ := strongQS_generator_flow_profiles ho he hq patch zs.1 zs.2
  change F z ∈ Ω ∧ N (F z) ∈ ball (0:Plane) ρ ∧ p (F z) = P (N (F z)) ∧ currentRatio B (F z) = L (N (F z))
  rw [nl]
  exact ⟨patch.inside z zs,hz.2,pr,lr⟩

/-- Chain rule in the two physical directions, in the exact form needed by pressure
and parallel-current elimination. The real additive constant in the first label
drops out of its physical differential. -/
theorem tokamak_profile_differential {Ω : Set V} {B : Field} {p f : Scalar} {S : Plane → ℝ}
    {H : ℝ} {y : V} (he : Equilibrium Ω B p) (hy : y ∈ closure Ω)
    (ss : DifferentiableAt ℝ S (tokamakMagneticObservations B H y))
    (factor : f =ᶠ[𝓝 y] S ∘ tokamakMagneticObservations B H) :
    let w := tokamakMagneticObservations B H y
    fderiv ℝ f y = (fderiv ℝ S w (1,0)) • fderiv ℝ (strength B) y +
      (fderiv ℝ S w (0,1)) • fderiv ℝ (alongB B) y := by
  intro w
  have sm := data_smooth (smoothAt_of_near he.smoothB hy)
  have nD := (((sm.1.differentiableAt (by simp)).hasFDerivAt.sub_const H).prodMk
    (sm.2.1.differentiableAt (by simp)).hasFDerivAt)
  have der := ss.hasFDerivAt.comp y nD
  rw [factor.fderiv_eq,show fderiv ℝ (S ∘ tokamakMagneticObservations B H) y = _ from der.fderiv]
  ext1 v
  let c := fderiv ℝ (strength B) y v
  let d := fderiv ℝ (alongB B) y v
  have pair : ((c,d) : Plane) = c • (1,0) + d • (0,1) := by simp
  change fderiv ℝ S w (c,d) = fderiv ℝ S w (1,0) * c + fderiv ℝ S w (0,1) * d
  rw [pair,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

#print axioms tokamak_profile_differential
#print axioms strongQS_generator_flow_profiles
#print axioms strongQS_axis_smooth_profiles
end QSR.Target
