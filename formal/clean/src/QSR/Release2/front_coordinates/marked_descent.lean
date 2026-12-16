import QSR.Release2.front_coordinates.periodic_descent
import QSR.Release2.front_coordinates.physical_crossing

noncomputable section
namespace QSR.FrontCoordinates.ActualChart
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontInvariant QSR.FrontDescent
open QSR.FrontCutoff QSR.FrontBox QSR.FrontVolume
open Set Filter Function Metric
open scoped Topology ContDiff

private theorem pack_closed_labels {r : ℝ} {w : ℝ×ℝ} (hw : w∈closedBall (0:ℝ×ℝ) (r/2)) :
    w.1∈Icc (-(r/2)) (r/2) ∧ w.2∈Icc (-(r/2)) (r/2) := by
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hw
  exact ⟨abs_le.mp hw.1,abs_le.mp hw.2⟩

/-- A fixed thickness precedes every smooth periodic trial. Its actual physical
extension is compactly supported in the same volume cell and in the prescribed open
common-weight neighborhood. The trial need only be locally smooth in the label disk. -/
theorem descend_test_in_box {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (c : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (D : PhysicalBox) (per : D.period=1) (l0 : D.l₀= -(r/2)) (l1 : D.l₁=r/2)
    (r0 : D.r₀= -(r/2)) (r1 : D.r₁=r/2)
    (agree : ∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder)
    {O : Set V} (op : IsOpen O) (core : coreCircle F H⊆O) :
    ∃ a : ℝ,∃ ha : 0<a,2*a<r/2 ∧ ∀ v : Cyl→ℝ,
      (∀ q : Cyl,q.2∈ball (0:ℝ×ℝ) r → ContDiffAt ℝ ∞ v q) →
      (∀ w,Periodic (fun t => v (t,w)) 1) →
      ∃ g : Smooth,g.CS ∧ tsupport g.value⊆O ∩ D.image ∧ ∀ q : Cyl,q.2∈ball (0:ℝ×ℝ) r →
        g (periodicPosition F H q)=tagBump a ha q.2*v q := by
  let E := periodicPosition F H
  have geometry (q : Cyl) (hw : q.2∈ball (0:ℝ×ℝ) r) :
      ContDiffAt ℝ ∞ E q ∧ (fderiv ℝ E q).IsInvertible :=
    ⟨(c.periodic_fields dom eq qs hw).2.1,(actual_rotation_components (a:=0) (o:=0) dom eq qs c hw).1⟩
  have su (x : V) (ix : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure ix)).of_le
    (show (1:WithTop ℕ∞)≤∞ by simp)
  have sr : ContDiffOn ℝ ∞ (fun w : ℝ×ℝ => H w.1) (ball 0 r) :=
    fun _ hw => (c.return_smoothAt hw).contDiffWithinAt
  obtain ⟨_,_,germs,_⟩ := QSR.FrontPeriodic.normalized_flow_extension c.patch su c.smooth sr c.returns
  have closed (q : Cyl) (h : q∈Icc 0 1 ×ˢ ball (0:ℝ×ℝ) r) : E q=normalized F H q := (germs q h).1.self_of_nhds
  have coreIn : Icc (0:ℝ) 1 ×ˢ ({0}:Set (ℝ×ℝ)) ⊆ interior (E ⁻¹' O) := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    obtain rfl : w=0 := hw
    have m : (0:ℝ×ℝ)∈ball 0 r := mem_ball_self c.positive
    have co : E (t,0)∈O := (closed _ ⟨ht,m⟩).symm ▸ core (mem_image_of_mem _ ht)
    exact mem_interior_iff_mem_nhds.mpr ((geometry _ m).1.continuousAt.preimage_mem_nhds (op.mem_nhds co))
  obtain ⟨I,W,_,ow,si,sw,tube⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior coreIn
  obtain ⟨b,bp,bw⟩ := Metric.mem_nhds_iff.mp (ow.mem_nhds (sw (mem_singleton _)))
  let a := min r b/8
  have hp : 0<a := div_pos (lt_min c.positive bp) (by norm_num)
  have ar : 2*a<r/2 := by dsimp [a]; linarith [min_le_left r b,c.positive]
  have ab : 2*a<b := by dsimp [a]; linarith [min_le_right r b,bp]
  let K := closedBall (0:ℝ×ℝ) (2*a)
  have kb : K⊆ball (0:ℝ×ℝ) r := closedBall_subset_ball (by linarith [c.positive])
  have cover (q : Cyl) (hq : q∈Icc 0 1 ×ˢ K) : E q∈O ∩ D.image := by
    obtain ⟨t,w⟩ := q
    obtain ⟨ht,hw⟩ := hq
    refine ⟨interior_subset (s:=E ⁻¹' O) (tube ⟨si ht,bw (closedBall_subset_ball ab hw)⟩),?_⟩
    let t' : ℝ := if t=0 then 1 else t
    have tmem : t'∈Ioc (0:ℝ) 1 := by
      by_cases h : t=0
      · simp [t',h]
      · simpa [t',h] using And.intro (lt_of_le_of_ne ht.1 (Ne.symm h)) ht.2
    have same : normalized F H (t',w)=E (t,w) := by
      rw [closed _ ⟨ht,kb hw⟩]
      by_cases h : t=0
      · simpa [t',h] using c.seam w (kb hw)
      · simp [t',h]
    have labels := pack_closed_labels (closedBall_subset_closedBall ar.le hw)
    let x := unpack.symm (w.2,w.1,t')
    have uc : unpack x=(w.2,w.1,t') := unpack.apply_symm_apply _
    have cm : x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Ioc 0 1) := by
      unfold parameterBox
      rw [mem_preimage,uc]
      exact ⟨labels.2,labels.1,tmem⟩
    refine ⟨x,?_,?_⟩
    · rw [l0,l1,r0,r1,per]; exact cm
    · rw [(agree _ ⟨cm.1,cm.2.1,Ioc_subset_Icc_self cm.2.2⟩).self_of_nhds]
      change normalized F H (coordOrder x)=E (t,w)
      rw [coordOrder_unpack,uc]; exact same
  refine ⟨a,hp,ar,?_⟩
  intro v smooth perV
  let f := fun q : Cyl => tagBump a hp q.2*v q
  have sf (q : Cyl) (hq : q.2∈ball (0:ℝ×ℝ) r) : ContDiffAt ℝ ∞ f q :=
    ((tagBump a hp).contDiff.contDiffAt.comp q contDiffAt_snd).mul (smooth q hq)
  have zf (q : Cyl) (_ : q.2∈ball (0:ℝ×ℝ) r) (out : q.2∉K) : f q=0 := by
    have d : 2*a<dist q.2 0 := lt_of_not_ge out
    exact mul_eq_zero_of_left ((tagBump a hp).zero_of_le_dist d.le) _
  have re (q : Cyl) : E (rep q)=E q := by
    change normalized F H (toIcoMod zero_lt_one 0 (toIcoMod zero_lt_one 0 q.1),q.2)=_
    rw [(toIcoMod_eq_self zero_lt_one).mpr (toIcoMod_mem_Ico zero_lt_one 0 q.1)]
    rfl
  have ij : InjOn E (Ico 0 1 ×ˢ ball (0:ℝ×ℝ) r) := by
    intro x hx z hz h
    exact c.injective hx hz ((closed x ⟨Ico_subset_Icc_self hx.1,hx.2⟩).symm.trans
      (h.trans (closed z ⟨Ico_subset_Icc_self hz.1,hz.2⟩)))
  obtain ⟨g,cg,sg,ag⟩ := compact_descent isOpen_ball (isCompact_closedBall _ _) kb geometry re ij sf
    (fun w t => congrArg (fun z => tagBump a hp w*z) (perV w t)) zf
  exact ⟨g,cg,sg.trans (image_subset_iff.mpr cover),ag⟩

#print axioms descend_test_in_box
end QSR.FrontCoordinates.ActualChart
