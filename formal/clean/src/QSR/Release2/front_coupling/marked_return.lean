import QSR.Release2.front_coupling.marked_injective

/-! True-generator time and smooth positive return on an entire two-label disk. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.TokamakTaylor
open Matrix Set Function Metric Filter
open scoped Topology ContDiff Interval
open private total_smooth from QSR.Release2.front_coupling.marked_tube
open private immersion from QSR.Release2.front_coupling.marked_speed

private theorem clock_half_open {Q : ℝ→ℝ} {R L : ℝ} (rr : 0<R)
    (cq : ContinuousOn Q (Icc 0 R)) (ij : InjOn Q (Icc 0 R))
    (base : Q 0=0) (len : |Q R|=L) {s t : ℝ} (hs : s∈Ico 0 R) (ht : t∈Ico 0 R) :
    |Q s-Q t|<L ∧ Q s∈Icc (-L) L ∧ Q t∈Icc (-L) L := by
  have lo : (0:ℝ)∈Icc 0 R := ⟨le_rfl,rr.le⟩
  have hi : R∈Icc 0 R := ⟨rr.le,le_rfl⟩
  have ss := Ico_subset_Icc_self hs
  have tt := Ico_subset_Icc_self ht
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' rr.le cq ij with mono|anti
  · have sr := mono ss hi hs.2
    have tr := mono tt hi ht.2
    have zs := mono.monotoneOn lo ss hs.1
    have zt := mono.monotoneOn lo tt ht.1
    have zr := mono lo hi rr
    rw [base] at zs zt zr
    rw [abs_of_pos zr] at len
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · have sr := anti ss hi hs.2
    have tr := anti tt hi ht.2
    have zs := anti.antitoneOn lo ss hs.1
    have zt := anti.antitoneOn lo tt ht.1
    have zr := anti lo hi rr
    rw [base] at zs zt zr
    rw [abs_of_neg zr] at len
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Original generator, smooth transverse return time, and the two measured
physical labels, including the pure-pairing case. -/
theorem marked_physical_flow_return {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (changes : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0) :
    ∃ (J : Set ℝ) (r : ℝ) (F : Cyl→V) (R : ℝ×ℝ→ℝ), 0<r ∧
      GeneratorFlowPatch Ω u J (ball 0 r) F ∧ ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r) ∧
      ContDiffOn ℝ ∞ R (ball 0 r) ∧ (∀ w∈ball 0 r, 0<R w ∧ R w∈J ∧ F (R w,w)=F (0,w)) ∧
      (∀ q∈J ×ˢ ball 0 r, (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=q.2) ∧
      (fun t : ℝ => F (t,0)) '' J = range (fun t => rotate a o t y) ∧
      (B y ⬝ᵥ u y=0 → InjOn F {q | q.2∈ball 0 r ∧ q.1∈Ico 0 (R q.2)}) ∧
      (∀ w∈ball 0 r, alongB B (F (0,w))≠0) ∧
      ∀ q∈J ×ˢ ball 0 r, Function.Bijective (fderiv ℝ F q) ∧ ∃ e : PartialHomeomorph Cyl V,
        (e : Cyl→V)=F ∧ q∈e.source ∧ ContDiffAt ℝ ∞ e.symm (F q) := by
  let L := 2*Real.pi/Real.sqrt (a ⬝ᵥ a)
  let γ := fun t => rotate a o t y
  obtain ⟨lp,turn⟩ := turn_period a ax
  change 0<L at lp
  have per : Function.Periodic γ L := fun s => by simp [γ,rotate,turn s,L]
  let I := Ioo (-L-1) (L+1)
  obtain ⟨O,r₀,P,v,oo,contained,rp,ps,ins,mid,lab,slice,seam,vs,gen⟩ :=
    marked_generator_in_labels dom eq qs ax axisValue iy pos changes covered (J:=Icc (-L-1) (L+1)) isCompact_Icc
  obtain ⟨rA,rAp,_,inject⟩ : ∃ rA>0, ball (0:ℝ×ℝ) rA⊆ball 0 r₀ ∧ (B y ⬝ᵥ u y=0 →
      ∀ q∈Icc (-L-1) (L+1) ×ˢ ball 0 rA, ∀ z∈Icc (-L-1) (L+1) ×ˢ ball 0 rA,
        |q.1-z.1|<L → P q=P z → q=z) := by
    by_cases h : B y ⬝ᵥ u y=0
    · obtain ⟨r',pr,inc,inj⟩ := marked_half_open_injective dom eq qs ax axisValue iy pos changes h covered
        oo rp ps mid lab slice isCompact_Icc contained
      exact ⟨r',pr,inc,fun _ => inj⟩
    · exact ⟨r₀,rp,Subset.rfl,fun x => (h x).elim⟩
  have sub : I⊆O := fun _ h => contained ⟨h.1.le,h.2.le⟩
  have oi : IsOpen I := isOpen_Ioo
  have ci : Convex ℝ I := convex_Ioo _ _
  have lm : -L∈I := ⟨by linarith,by linarith⟩
  have rm : L∈I := ⟨by linarith,by linarith⟩
  have zm : (0:ℝ)∈I := ⟨by linarith,by linarith⟩
  have lr : -L≤L := by linarith
  have seg0 : (0:ℝ)∈uIcc (-L) L := by rw [uIcc_of_le lr]; exact ⟨by linarith,lp.le⟩
  let D := ball (0:ℝ×ℝ) r₀
  have dz : 0∈D := mem_ball_self rp
  have inc : I ×ˢ D⊆O ×ˢ D := prod_mono_left sub
  have sp q (m : q∈I ×ˢ D) := ps.contDiffAt ((oo.prod isOpen_ball).mem_nhds (inc m))
  have sv q (m : q∈I ×ˢ D) := vs.contDiffAt ((oo.prod isOpen_ball).mem_nhds (inc m))
  have vn q (m : q∈I ×ˢ D) := (gen q (inc m)).1
  obtain ⟨J,ρ,Q,inv⟩ := tokamak_uniform_clock_inverse oi isOpen_ball ci dz lm rm seg0 sv vn
  let F := fun q : Cyl => P (Q q,q.2)
  obtain ⟨patch,first,center⟩ := tokamak_clock_generator_flow_patch inv (ins.mono inc Subset.rfl)
    sp (fun q m => (gen q (inc m)).2.1)
  have args (q : Cyl) (m : q∈J ×ˢ ball 0 ρ) : (Q q,q.2)∈I ×ˢ D := ⟨inv.angleIn q m,inv.labelsIn m.2⟩
  have trueLabels (q : Cyl) (m : q∈J ×ˢ ball 0 ρ) :
      (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=q.2 := lab _ (inc (args q m))
  have smoothF (q : Cyl) (m : q∈J ×ˢ ball 0 ρ) : ContDiffAt ℝ ∞ F q :=
    (sp _ (args q m)).comp q ((inv.regular q m).prodMk contDiffAt_snd)
  let clock := tokamakAngleClock v
  let C := fun s : ℝ => clock (s,0)
  have getClock s w (hs : s∈I) (hw : w∈D) := tokamak_angle_clock_smooth oi isOpen_ball ci zm sv vn hs hw
  have inIcc : Icc (-L) L⊆I := by intro s hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have cinj : InjOn C (Icc (-L) L) := by
    intro s hs t ht same
    have e := congrArg (fun j => Q (j,(0:ℝ×ℝ))) same
    change Q (clock (s,0),0)=Q (clock (t,0),0) at e
    rw [inv.centerAngle s (uIcc_of_le lr ▸ hs),inv.centerAngle t (uIcc_of_le lr ▸ ht)] at e
    exact e
  have contC : ContinuousOn C (Icc (-L) L) := fun s hs =>
    (getClock s 0 (inIcc hs) dz).2.1.continuousAt.continuousWithinAt
  have c0 : C 0=0 := by simp [C,clock,tokamakAngleClock]
  have ends : ∃ s∈uIcc (-L) L, 0<C s ∧ γ s=γ 0 ∧ |s|=L := by
    have zc : (0:ℝ)∈Icc (-L) L := ⟨by linarith,lp.le⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' lr contC cinj with mono|anti
    · exact ⟨L,right_mem_uIcc,c0 ▸ mono zc (right_mem_Icc.mpr lr) lp,by simpa using per 0,abs_of_pos lp⟩
    · exact ⟨-L,left_mem_uIcc,c0 ▸ anti (left_mem_Icc.mpr lr) zc (by linarith),by simpa using per.neg 0,by simp [abs_of_pos lp]⟩
  obtain ⟨s,hs,positive,same,slen⟩ := ends
  have si := ci.ordConnected.uIcc_subset lm rm hs
  let R := fun w : ℝ×ℝ => clock (s,w)
  have tc (w : ℝ×ℝ) (hw : w∈D) : ContDiffAt ℝ ∞ R w := ((getClock s w si hw).1).comp w (contDiffAt_const.prodMk contDiffAt_id)
  have timeNear : ∀ᶠ w in 𝓝 (0:ℝ×ℝ), R w∈J := (tc 0 dz).continuousAt.tendsto (inv.timeOpen.mem_nhds (inv.covers s hs))
  have posNear : ∀ᶠ w in 𝓝 (0:ℝ×ℝ), 0<R w := (tc 0 dz).continuousAt.eventually (Ioi_mem_nhds positive)
  have close := seam s (sub si) 0 (sub zm) same
  have firstPos : F (0,0)=y := (first 0 (mem_ball_self inv.radiusPos)).trans ((mid 0 (sub zm)).trans
    (by simp [rotate]))
  have sn := (smoothF (0,0) ⟨inv.zeroMem,mem_ball_self inv.radiusPos⟩).comp (0:ℝ×ℝ)
    (contDiffAt_const.prodMk contDiffAt_id)
  have sg := (QSR.VacuumRank.data_smooth (smoothAt_of_near eq.smoothB
    (subset_closure (patch.inside (0,0) ⟨inv.zeroMem,mem_ball_self inv.radiusPos⟩)))).2.1
  have cg : ContinuousAt (fun w : ℝ×ℝ => alongB B (F (0,w))) 0 := (sg.comp (g:=alongB B) (0:ℝ×ℝ) sn).continuousAt
  have alive := cg.eventually_ne (show alongB B (F (0,0))≠0 by rwa [firstPos])
  obtain ⟨r,rr,small⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:ℝ×ℝ) inv.radiusPos)
    (inter_mem timeNear (inter_mem posNear (inter_mem close (inter_mem (ball_mem_nhds 0 rAp) alive)))))
  have incl : ball (0:ℝ×ℝ) r⊆ball 0 ρ := fun _ h => (small h).1
  have patch' : GeneratorFlowPatch Ω u J (ball 0 r) F :=
    ⟨inv.timeOpen,inv.timeConvex,inv.zeroMem,isOpen_ball,fun q m => patch.inside q ⟨m.1,incl m.2⟩,
      fun q m => patch.regular q ⟨m.1,incl m.2⟩,fun q m => patch.velocity q ⟨m.1,incl m.2⟩⟩
  refine ⟨J,r,F,R,rr,patch',fun q m => (smoothF q ⟨m.1,incl m.2⟩).contDiffWithinAt,
    fun w hw => (tc w (inv.labelsIn (incl hw))).contDiffWithinAt,?_,fun q hq => trueLabels q ⟨hq.1,incl hq.2⟩,?_,?_,fun w hw => (small hw).2.2.2.2.2,?_⟩
  · intro w hw
    refine ⟨(small hw).2.2.1,(small hw).2.1,?_⟩
    change P (Q (tokamakAngleClock v (s,w),w),w)=F (0,w)
    rw [inv.angleAtClock s si w (incl hw)]
    exact (small hw).2.2.2.1.trans (first w (incl hw)).symm
  · apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨Q (t,0),(mid _ (sub (inv.angleIn (t,0) ⟨ht,mem_ball_self inv.radiusPos⟩))).symm⟩
    · intro x hx
      change x∈range γ at hx
      rw [←per.image_Icc lp 0] at hx
      obtain ⟨θ,hθ,rfl⟩ := hx
      have seg : θ∈uIcc (-L) L := by rw [uIcc_of_le lr]; exact ⟨by linarith [hθ.1],by simpa using hθ.2⟩
      exact ⟨C θ,inv.covers θ seg,(center θ seg).trans (mid θ (sub (ci.ordConnected.uIcc_subset lm rm seg)))⟩
  · intro pure
    rintro ⟨t,w⟩ ⟨hw,ht⟩ ⟨t',w'⟩ ⟨hw',ht'⟩ samePt
    have segment {z : ℝ×ℝ} (hz : z∈ball (0:ℝ×ℝ) r) : Icc 0 (R z)⊆J :=
      patch.timeConvex.ordConnected.out patch.zeroMem (small hz).2.1
    have m : (t,w)∈J ×ˢ ball 0 ρ := ⟨segment hw (Ico_subset_Icc_self ht),incl hw⟩
    have m' : (t',w')∈J ×ˢ ball 0 ρ := ⟨segment hw' (Ico_subset_Icc_self ht'),incl hw'⟩
    obtain rfl : w=w' := (trueLabels _ m).symm.trans (samePt ▸ trueLabels _ m')
    let A := fun q : ℝ => Q (q,w)
    have cont : ContinuousOn A (Icc 0 (R w)) := fun t ht =>
      ((inv.regular (t,w) ⟨segment hw ht,incl hw⟩).continuousAt.comp (f:=fun b : ℝ => (b,w))
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    have inj : InjOn A (Icc 0 (R w)) := by
      intro d hd e he equal
      have lft := inv.clockEq (d,w) ⟨segment hw hd,incl hw⟩
      have rgt := inv.clockEq (e,w) ⟨segment hw he,incl hw⟩
      change Q (d,w)=Q (e,w) at equal
      exact lft.symm.trans (equal ▸ rgt)
    have finish : A (R w)=s := inv.angleAtClock s si w (incl hw)
    obtain ⟨short,_,_⟩ := clock_half_open (small hw).2.2.1 cont inj (inv.zeroAngle w (incl hw))
      (finish ▸ slen) ht ht'
    have inClosed {b : ℝ} (hb : b∈I) : b∈Icc (-L-1) (L+1) := ⟨hb.1.le,hb.2.le⟩
    have tE := inject pure (Q (t,w),w) ⟨inClosed (inv.angleIn _ m),(small hw).2.2.2.2.1⟩
      (Q (t',w),w) ⟨inClosed (inv.angleIn _ m'),(small hw).2.2.2.2.1⟩ short samePt
    exact Prod.ext (inj (Ico_subset_Icc_self ht) (Ico_subset_Icc_self ht') (congrArg Prod.fst tE)) rfl
  · intro q hq
    have m : q∈J ×ˢ ball 0 ρ := ⟨hq.1,incl hq.2⟩
    have gi := gen _ (inc (args q m))
    have den : fderiv ℝ P (Q q,q.2) et≠0 := fun e =>
      (show et≠(0:Cyl) by simp [et]) (gi.2.2.1.1 (e.trans (map_zero (fderiv ℝ P (Q q,q.2))).symm))
    have un : u (F q)≠0 := gi.2.1 ▸ smul_ne_zero gi.1 den
    have ip := patch.inside q m
    apply immersion (inv.timeOpen.prod isOpen_ball) trueLabels m (smoothF q m)
      ((smoothAt_of_near qs.flux.smoothFlux (subset_closure ip)).differentiableAt (by simp))
      ((total_smooth eq ip).differentiableAt (by simp))
    exact patch.velocity q m ▸ un

#print axioms marked_physical_flow_return
end QSR.FrontMark
