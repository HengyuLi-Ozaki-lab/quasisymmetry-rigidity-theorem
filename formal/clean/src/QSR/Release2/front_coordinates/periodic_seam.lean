import QSR.Release2.front_coupling.marked_chart
import QSR.TokamakSeam

/-! The normalized return clock depends on the physical flux label. -/
noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.TokamakTaylor QSR.CircleElimination
open Set Filter Function Metric
open scoped Topology ContDiff Interval

/-- The time shift is variable in both transverse labels. Full joint agreement follows
from autonomous ODE uniqueness with a single physical Lipschitz neighborhood. -/
theorem variable_return_seam {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl → V} (patch : GeneratorFlowPatch Ω u I D F)
    (su : ∀ y∈Ω, ContDiffAt ℝ 1 u y) {R : Plane→ℝ} (cr : ContinuousOn R D)
    (ht : ∀ w∈D, R w∈I) (loop : ∀ w∈D, F (R w,w)=F (0,w))
    {w : Plane} (hw : w∈D) : (fun p : Cyl => F (p.1+R p.2,p.2)) =ᶠ[𝓝 (0,w)] F := by
  let U := I ×ˢ D
  let sh := fun z : Cyl => (z.1+R z.2,z.2)
  have csh : ContinuousAt sh (0,w) :=
    (continuousAt_fst.add ((cr.continuousAt (patch.labelsOpen.mem_nhds hw)).comp continuousAt_snd)).prodMk continuousAt_snd
  have m0 : ((0,w) : Cyl) ∈ U := ⟨patch.zeroMem,hw⟩
  have mt : sh (0,w) ∈ U := ⟨by simpa [sh] using ht w hw,hw⟩
  have op : IsOpen U := patch.timeOpen.prod patch.labelsOpen
  obtain ⟨K,S,nb,lip⟩ := (su _ (patch.inside _ m0)).exists_lipschitzOnWith
  have endval : F (sh (0,w)) = F (0,w) := by simpa [sh] using loop w hw
  have close₀ := (patch.regular _ m0).continuousAt nb
  have closeT := ((patch.regular _ mt).continuousAt.comp csh)
    (show S ∈ 𝓝 (F (sh (0,w))) from endval.symm ▸ nb)
  have joint : ∀ᶠ z in 𝓝 ((0,w) : Cyl), z ∈ U ∧ sh z ∈ U ∧ F z ∈ S ∧ F (sh z) ∈ S := by
    filter_upwards [op.mem_nhds m0,csh (op.mem_nhds mt),close₀,closeT] with z h0 hT hF hFT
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
    (f := fun t : ℝ => F (t+R z,z)) (g := fun t : ℝ => F (t,z))
    (fun t hI => by
      have inside := atPair t (ballEq.symm ▸ hI) z m.2
      exact ⟨(der (t+R z) z inside.2.1).comp_add_const t (R z),inside.2.2.2⟩)
    (fun t hI => by
      have inside := atPair t (ballEq.symm ▸ hI) z m.2
      exact ⟨der t z inside.1,inside.2.2.1⟩)
    (by simpa using eqw)
  exact both (ballEq ▸ m.1)

/-- Purely local gluing on an angle strip; the formula uses the half-open representative,
but agrees as a joint germ at both ends of the closed period. -/
theorem extend_strip {T : ℝ} (hT : 0<T) {D : Set Plane} {F : Cyl→V}
    (fs : ∀ q∈Icc 0 T ×ˢ D, ContDiffAt ℝ ∞ F q)
    (seam : ∀ {w}, w∈D → (fun p : Cyl => F (p.1+T,p.2)) =ᶠ[𝓝 (0,w)] F) :
    let E := fun z : Cyl => F (toIcoMod hT 0 z.1,z.2)
    (∀ w, Periodic (fun t => E (t,w)) T) ∧ ContDiffOn ℝ ∞ E (univ ×ˢ D) ∧
      ∀ q∈Icc 0 T ×ˢ D, E =ᶠ[𝓝 q] F := by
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
    filter_upwards [band,seam hw] with z hz seam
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
    have loc : ContDiffAt ℝ ∞ E (s,q.2) := (fs (s,q.2) ⟨⟨hs.1,hs.2.le⟩,hw⟩).congr_of_eventuallyEq (germ hs hw)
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
  filter_upwards [tend.eventually (germ0 hw),tend.eventually (seam hw)]
    with z e s
  have restore : (back z).1+T=z.1 := sub_add_cancel _ _
  have periodicity := shift (back z)
  rw [restore] at periodicity
  change F ((back z).1+T,(back z).2) = F (back z) at s
  rw [restore] at s
  exact periodicity.trans (e.trans s.symm)


#print axioms variable_return_seam
#print axioms extend_strip
end QSR.FrontPeriodic
