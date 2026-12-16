import QSR.TokamakMeanDisplacement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Order.ToIntervalMod

/-! Smooth extension of the true generator chart through the periodic seam.
Equality is joint in time and the two physical labels. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination Set Filter Function Metric
open scoped Topology ContDiff Interval

theorem tokamak_flow_return_seam {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F)
    (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y) {T : ℝ} (ht : T ∈ I)
    (loop : ∀ w ∈ D, F (T,w) = F (0,w)) {w : Plane} (hw : w ∈ D) :
    (fun p : Cyl => F (p.1+T,p.2)) =ᶠ[𝓝 (0,w)] F := by
  let U := I ×ˢ D
  let sh := fun z : Cyl => (z.1+T,z.2)
  have csh : Continuous sh := (continuous_fst.add continuous_const).prodMk continuous_snd
  have m0 : ((0,w) : Cyl) ∈ U := ⟨patch.zeroMem,hw⟩
  have mt : sh (0,w) ∈ U := ⟨by simpa [sh] using ht,hw⟩
  have op : IsOpen U := patch.timeOpen.prod patch.labelsOpen
  obtain ⟨K,S,nb,lip⟩ := (su _ (patch.inside _ m0)).exists_lipschitzOnWith
  have endval : F (sh (0,w)) = F (0,w) := by simpa [sh] using loop w hw
  have close₀ := (patch.regular _ m0).continuousAt nb
  have closeT := ((patch.regular _ mt).continuousAt.comp csh.continuousAt)
    (show S ∈ 𝓝 (F (sh (0,w))) from endval.symm ▸ nb)
  have joint : ∀ᶠ z in 𝓝 ((0,w) : Cyl), z ∈ U ∧ sh z ∈ U ∧ F z ∈ S ∧ F (sh z) ∈ S := by
    filter_upwards [op.mem_nhds m0,csh.continuousAt (op.mem_nhds mt),close₀,closeT] with z h0 hT hF hFT
    exact ⟨h0,hT,hF,hFT⟩
  obtain ⟨ε,hε,h⟩ := eventually_nhds_iff_ball.mp joint
  have atPair (s : ℝ) (hs : s ∈ ball (0:ℝ) ε) (z : Plane) (hz : z ∈ ball w ε) :=
    h (s,z) (ball_prod_same (0:ℝ) w ε ▸ (show (s,z) ∈ ball (0:ℝ) ε ×ˢ ball w ε from ⟨hs,hz⟩))
  have der (s : ℝ) (v : Plane) (mv : (s,v) ∈ U) :
      HasDerivAt (fun t : ℝ => F (t,v)) (u (F (s,v))) s := by
    have arg : HasDerivAt (fun t : ℝ => (t,v)) ((1,0):Cyl) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s v)
    rw [← patch.velocity _ mv]
    exact ((patch.regular _ mv).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s arg
  apply eventually_nhds_iff_ball.mpr
  refine ⟨ε,hε,?_⟩
  rintro ⟨s,z⟩ m
  rw [← ball_prod_same] at m
  have zero : (0:ℝ) ∈ ball 0 ε := mem_ball_self hε
  have eqw := loop z (atPair 0 zero z m.2).1.2
  have ballEq := Real.ball_eq_Ioo (0:ℝ) ε
  have both := ODE_solution_unique_of_mem_Ioo (v := fun _ => u) (s := fun _ => S)
    (fun _ _ => lip) (ballEq ▸ zero)
    (f := fun t : ℝ => F (t+T,z)) (g := fun t : ℝ => F (t,z))
    (fun t hI => by
      have inside := atPair t (ballEq.symm ▸ hI) z m.2
      exact ⟨(der (t+T) z inside.2.1).comp_add_const t T,inside.2.2.2⟩)
    (fun t hI => by
      have inside := atPair t (ballEq.symm ▸ hI) z m.2
      exact ⟨der t z inside.1,inside.2.2.1⟩)
    (by simpa using eqw)
  exact both (ballEq ▸ m.1)

#print axioms tokamak_flow_return_seam

/-- Extend the actual flow periodically. On the closed fundamental time
interval it agrees as a joint smooth germ even at the two endpoints. -/
theorem tokamak_periodic_flow_extension {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y) {T : ℝ} (hT : 0 < T) (endT : T ∈ I)
    (loop : ∀ w ∈ D, F (T,w) = F (0,w)) :
    let E := fun z : Cyl => F (toIcoMod hT 0 z.1,z.2)
    (∀ w, Periodic (fun t => E (t,w)) T) ∧ ContDiffOn ℝ ∞ E (univ ×ˢ D) ∧
      ∀ q ∈ Icc 0 T ×ˢ D, E =ᶠ[𝓝 q] F := by
  intro E
  have perm (n : ℤ) (z : Cyl) : E (z.1+n • T,z.2) = E z := by
    change F (toIcoMod hT 0 (z.1+n • T),z.2) = F (toIcoMod hT 0 z.1,z.2)
    rw [toIcoMod_add_zsmul]
  have shift (z : Cyl) : E (z.1+T,z.2) = E z := by simpa using perm 1 z
  have agree {s : ℝ} (hs : s ∈ Ico 0 T) (w : Plane) : E (s,w) = F (s,w) := by
    change F (toIcoMod hT 0 s,w) = F (s,w)
    rw [(toIcoMod_eq_self hT).mpr (by simpa only [zero_add] using hs)]
  have germ0 {w : Plane} (hw : w ∈ D) : E =ᶠ[𝓝 (0,w)] F := by
    have band : ∀ᶠ z : Cyl in 𝓝 (0,w), z.1 ∈ Ioo (-T) T :=
      continuous_fst.continuousAt (Ioo_mem_nhds (neg_lt_zero.mpr hT) hT)
    filter_upwards [band,tokamak_flow_return_seam patch su endT loop hw] with z hz seam
    by_cases h : 0 ≤ z.1
    · exact agree ⟨h,hz.2⟩ _
    · have hn : z.1 < 0 := lt_of_not_ge h
      have side : z.1+T ∈ Ico 0 T := ⟨by linarith [hz.1],by linarith⟩
      exact (shift z).symm.trans ((agree side _).trans seam)
  have germInterior {t : ℝ} (ht : t ∈ Ioo 0 T) (w : Plane) : E =ᶠ[𝓝 (t,w)] F := by
    have band : ∀ᶠ z : Cyl in 𝓝 (t,w), z.1 ∈ Ioo 0 T := continuous_fst.continuousAt (isOpen_Ioo.mem_nhds ht)
    filter_upwards [band] with z hz
    exact agree ⟨hz.1.le,hz.2⟩ _
  have germ {t : ℝ} (ht : t ∈ Ico 0 T) {w : Plane} (hw : w ∈ D) : E =ᶠ[𝓝 (t,w)] F := by
    rcases ht.1.eq_or_lt with eq|lt
    · subst t; exact germ0 hw
    · exact germInterior ⟨lt,ht.2⟩ w
  have reduce (n : ℤ) : E = fun z : Cyl => E (z.1-n • T,z.2) := by
    funext z
    simpa only [neg_smul,sub_eq_add_neg] using (perm (-n) z).symm
  have smooth (q : Cyl) (hw : q.2 ∈ D) : ContDiffAt ℝ ∞ E q := by
    let n := toIcoDiv hT 0 q.1
    let s := toIcoMod hT 0 q.1
    have hs : s ∈ Ico 0 T := toIcoMod_mem_Ico' hT q.1
    have it : s ∈ I := patch.timeConvex.ordConnected.out patch.zeroMem endT ⟨hs.1,hs.2.le⟩
    have loc : ContDiffAt ℝ ∞ E (s,q.2) := (fs.contDiffAt ((patch.timeOpen.prod patch.labelsOpen).mem_nhds (show (s,q.2) ∈ I ×ˢ D from ⟨it,hw⟩))).congr_of_eventuallyEq (germ hs hw)
    let back := fun z : Cyl => (z.1-n • T,z.2)
    have sb : ContDiffAt ℝ ∞ back q := (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
    have out : ContDiffAt ℝ ∞ (E ∘ back) q := loc.comp q sb
    exact (reduce n).symm ▸ out
  refine ⟨fun w t => shift (t,w),fun q hq => (smooth q hq.2).contDiffWithinAt,?_⟩
  rintro ⟨t,w⟩ ⟨ht,hw⟩
  rcases ht.2.lt_or_eq with lt|eq
  · exact germ ⟨ht.1,lt⟩ hw
  change t = T at eq
  subst t
  let back := fun z : Cyl => (z.1-T,z.2)
  have cb : Continuous back := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have reset : back (T,w) = (0,w) := by simp [back]
  have tend : Tendsto back (𝓝 (T,w)) (𝓝 (0,w)) := reset ▸ cb.continuousAt
  filter_upwards [tend.eventually (germ0 hw),tend.eventually (tokamak_flow_return_seam patch su endT loop hw)]
    with z e s
  have restore : (back z).1+T=z.1 := sub_add_cancel _ _
  have periodicity := shift (back z)
  rw [restore] at periodicity
  change F ((back z).1+T,(back z).2) = F (back z) at s
  rw [restore] at s
  exact periodicity.trans (e.trans s.symm)

#print axioms tokamak_periodic_flow_extension

/-- Any nonzero angular clock rate and any label-dependent phase offset give
the same zero mean for the actual displacement in a co-rotating component.
The period in the lifted physical angle is speedT, even for a multiple cover. -/
theorem tokamak_rephased_displacement_mean {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    (su : ∀ y ∈ Ω, ContDiffAt ℝ 1 u y) {T : ℝ} (hT : 0 < T) (endT : T ∈ I)
    (loop : ∀ w ∈ D, F (T,w) = F (0,w)) {b : V} (turn : Periodic (tokamakTurn b) T)
    (o : V) {speed : ℝ} (rate : speed ≠ 0) (δ : Plane → ℝ) (component : Plane → V →L[ℝ] ℝ)
    {w : Plane} (hw : w ∈ D) :
    let E := fun z : Cyl => F (toIcoMod hT 0 z.1,z.2)
    let U := tokamakTurnEquiv b
    let A := tokamakFlowAverage T U o F
    let g := fun t : ℝ => (U t).symm (E (t,w)-A (t,w))
    (∫ φ in (0:ℝ)..speed*T, component w (g ((φ-δ w)/speed))) = 0 := by
  intro E U A g
  obtain ⟨ep,es,agree⟩ := tokamak_periodic_flow_extension patch fs su hT endT loop
  let c := component w
  let f := fun t : ℝ => c (g t)
  have ps (t : ℝ) : g (t+T) = g t := by
    change tokamakTurn b (-(t+T)) (E (t+T,w)-(o+tokamakTurn b (t+T) _)) =
      tokamakTurn b (-t) (E (t,w)-(o+tokamakTurn b t _))
    have per : E (t+T,w) = E (t,w) := ep w t
    have rev : tokamakTurn b (-(t+T)) = tokamakTurn b (-t) := by
      rw [show -(t+T) = -t + -T by ring,turn.neg (-t)]
    rw [per,turn t,rev]
  have fp : Periodic f T := fun t => congrArg c (ps t)
  have seg := patch.timeConvex.ordConnected.uIcc_subset patch.zeroMem endT
  have integral := tokamak_flow_mean_displacement_zero hT.ne' seg fs b o hw
  have mean : (∫ t in (0:ℝ)..T, g t) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans integral
    have inside : t ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using ht
    change (U t).symm (E (t,w)-A (t,w)) = (U t).symm (F (t,w)-A (t,w))
    rw [show E (t,w) = F (t,w) from (agree (t,w) ⟨inside,hw⟩).eq_of_nhds]
  have intg : IntervalIntegrable g MeasureTheory.volume 0 T := by
    have dE : ContinuousOn (fun t : ℝ => E (t,w)) (uIcc 0 T) :=
      es.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨trivial,hw⟩)
    have du := (tokamakTurn_smooth b).continuous
    have dA : Continuous (fun t : ℝ => A (t,w)) := by
      change Continuous (fun t : ℝ => o+tokamakTurn b t (tokamakFlowMean T U o F w))
      exact continuous_const.add (du.clm_apply continuous_const)
    exact (((du.comp continuous_neg).continuousOn).clm_apply (dE.sub dA.continuousOn)).intervalIntegrable
  have mf : (∫ t in (0:ℝ)..T, f t) = 0 :=
    (c.intervalIntegral_comp_comm intg).trans (by rw [mean,map_zero])
  change (∫ φ in (0:ℝ)..speed*T, f ((φ-δ w)/speed)) = 0
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub f rate,zero_div,zero_sub,mul_div_cancel_left₀ _ rate]
  rw [show T-δ w/speed= -(δ w/speed)+T by ring,fp.intervalIntegral_add_eq _ 0,zero_add,mf,smul_zero]

#print axioms tokamak_rephased_displacement_mean
end QSR.Target
