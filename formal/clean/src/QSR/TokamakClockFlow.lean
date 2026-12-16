import QSR.TokamakClock
import QSR.TokamakReturn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.Convex

/-! Inversion of the angular clock on a full time-by-disk product and its
conversion to a genuine generator flow patch. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet Set Metric Filter Function
open scoped ContDiff Topology Interval
local notation "Label" => ℝ × ℝ
local notation "Chart" => ℝ × (ℝ × ℝ)

/-- Common time interval and inverse angle for all labels on a small disk. -/
structure TokamakClockInverse (I Dtime : Set ℝ) (D : Set Label) (v : Chart → ℝ)
    (a b ρ : ℝ) (Q : Chart → ℝ) : Prop where
  timeOpen : IsOpen Dtime
  timeConvex : Convex ℝ Dtime
  zeroMem : 0 ∈ Dtime
  radiusPos : 0 < ρ
  labelsIn : ball 0 ρ ⊆ D
  covers : ∀ s ∈ uIcc a b, tokamakAngleClock v (s,0) ∈ Dtime
  centerAngle : ∀ s ∈ uIcc a b, Q (tokamakAngleClock v (s,0),0) = s
  zeroAngle : ∀ w ∈ ball 0 ρ, Q (0,w) = 0
  angleIn : ∀ q ∈ Dtime ×ˢ ball 0 ρ, Q q ∈ I
  clockEq : ∀ q ∈ Dtime ×ˢ ball 0 ρ, tokamakAngleClock v (Q q,q.2) = q.1
  regular : ∀ q ∈ Dtime ×ˢ ball 0 ρ, ContDiffAt ℝ ∞ Q q
  velocity : ∀ q ∈ Dtime ×ˢ ball 0 ρ, fderiv ℝ Q q (1,0) = v (Q q,q.2)
  angleAtClock : ∀ s ∈ I, ∀ w ∈ ball 0 ρ, Q (tokamakAngleClock v (s,w),w) = s

/-- A regular clock with nonzero angular speed gives one smooth inverse on an
open convex time interval covering the entire centre segment and on one disk. -/
theorem tokamak_uniform_clock_inverse {I : Set ℝ} {D : Set Label} {a b : ℝ}
    (oi : IsOpen I) (od : IsOpen D) (ci : Convex ℝ I) (axis : (0 : Label) ∈ D)
    (ha : a ∈ I) (hb : b ∈ I) (origin : 0 ∈ uIcc a b)
    {v : Chart → ℝ} (reg : ∀ q ∈ I ×ˢ D, ContDiffAt ℝ ∞ v q)
    (nonzero : ∀ q ∈ I ×ˢ D, v q ≠ 0) :
    ∃ J ρ Q, TokamakClockInverse I J D v a b ρ Q := by
  classical
  let U := I ×ˢ D
  let S := tokamakAngleClock v
  let G : Chart → Chart := fun q => (S q,q.2)
  have opU : IsOpen U := oi.prod od
  have seg := ci.ordConnected.uIcc_subset ha hb
  have zeroI := seg origin
  have clock (s : ℝ) (w : Label) (hs : s ∈ I) (hw : w ∈ D) :=
    tokamak_angle_clock_smooth oi od ci zeroI reg nonzero hs hw
  have oneInj (w : Label) (hw : w ∈ D) : InjOn (fun s => S (s,w)) I := by
    have no {r t : ℝ} (hr : r ∈ I) (ht : t ∈ I) (lt : r < t) : S (r,w) ≠ S (t,w) := by
      intro equal
      have cover : Icc r t ⊆ I := ci.ordConnected.out hr ht
      obtain ⟨c,hc,z⟩ := exists_hasDerivAt_eq_zero (f := fun s => S (s,w))
        (f' := fun s => (v (s,w))⁻¹) lt
        (fun s hs => (clock s w (cover hs) hw).2.1.continuousAt.continuousWithinAt)
        equal (fun s hs => (clock s w (cover ⟨hs.1.le,hs.2.le⟩) hw).2.1)
      exact inv_ne_zero (nonzero _ ⟨cover ⟨hc.1.le,hc.2.le⟩,hw⟩) z
    intro r hr t ht eqn
    rcases lt_trichotomy r t with h | h | h
    · exact (no hr ht h eqn).elim
    · exact h
    · exact (no ht hr h eqn.symm).elim
  have injU : InjOn G U := by
    rintro ⟨s,w⟩ hs ⟨t,z⟩ ht eqn
    obtain rfl : w = z := congrArg Prod.snd eqn
    exact Prod.ext (oneInj w hs.2 hs.1 ht.1 (congrArg Prod.fst eqn)) rfl
  have ift (q : Chart) (hq : q ∈ U) : ∃ e : Chart ≃L[ℝ] Chart,
      ContDiffAt ℝ ∞ G q ∧ HasFDerivAt G (e : Chart →L[ℝ] Chart) q := by
    have hs := clock q.1 q.2 hq.1 hq.2
    let A := fderiv ℝ S q
    let L := A.prod (ContinuousLinearMap.snd ℝ ℝ Label)
    have ker : LinearMap.ker L.toLinearMap = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨t,w⟩ h
      obtain rfl : w = 0 := congrArg Prod.snd h
      have ht : A (t,0) = 0 := congrArg Prod.fst h
      have scale : A (t,0) = t * A (1,0) := by
        calc
          A (t,0) = A (t • ((1,0) : Chart)) := by simp
          _ = _ := by rw [map_smul]; rfl
      rw [scale] at ht
      have dt : A (1,0) ≠ 0 := hs.2.2.trans_ne (inv_ne_zero (nonzero q hq))
      rw [(mul_eq_zero.mp ht).resolve_right dt]
      rfl
    have sur : LinearMap.range L.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective).mp (LinearMap.ker_eq_bot.mp ker))
    let e := ContinuousLinearEquiv.ofBijective L ker sur
    refine ⟨e,hs.1.prodMk contDiffAt_snd,?_⟩
    change HasFDerivAt G L q
    exact (hs.1.differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd
  let inverse := invFunOn G U
  have left : LeftInvOn inverse G U := injU.leftInvOn_invFunOn
  have imageOpen : IsOpen (G '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨e,cq,dq⟩ := ift q hq
    rw [← (cq.hasStrictFDerivAt' dq (by simp)).map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (opU.mem_nhds hq)
  have smoothInv (p : Chart) (hp : p ∈ G '' U) : ContDiffAt ℝ ∞ inverse p := by
    obtain ⟨q,hq,rfl⟩ := hp
    obtain ⟨e,cq,dq⟩ := ift q hq
    have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
    have germ : inverse =ᶠ[𝓝 (G q)] cq.localInverse dq hn :=
      (cq.hasStrictFDerivAt' dq hn).localInverse_unique
        (Filter.mem_of_superset (opU.mem_nhds hq) fun y hy => left hy)
    exact (cq.to_localInverse dq hn).congr_of_eventuallyEq germ
  let K := (fun s => S (s,(0:Label))) '' uIcc a b
  have cs : ContinuousOn (fun s => S (s,(0:Label))) (uIcc a b) :=
    fun s hs => (clock s 0 (seg hs) axis).2.1.continuousAt.continuousWithinAt
  have compactK : IsCompact K := isCompact_uIcc.image_of_continuousOn cs
  have convexK : Convex ℝ K :=
    convex_iff_ordConnected.mpr (isPreconnected_uIcc.image _ cs).ordConnected
  have center : K ×ˢ ({0} : Set Label) ⊆ G '' U := by
    rintro ⟨t,w⟩ ⟨⟨s,hs,rfl⟩,rfl⟩
    exact ⟨(s,0),⟨seg hs,axis⟩,rfl⟩
  obtain ⟨V₁,V₂,o₁,o₂,k₁,k₂,product⟩ :=
    generalized_tube_lemma compactK isCompact_singleton imageOpen center
  obtain ⟨δ,hδ,hd⟩ := compactK.exists_thickening_subset_open o₁ k₁
  obtain ⟨ρ,hρ,bd⟩ := Metric.mem_nhds_iff.mp
    ((o₂.inter od).mem_nhds ⟨k₂ (mem_singleton _),axis⟩)
  let J := thickening δ K
  have cover (s : ℝ) (hs : s ∈ uIcc a b) : S (s,0) ∈ J :=
    self_subset_thickening hδ K ⟨s,hs,rfl⟩
  have zclock (w : Label) : S (0,w) = 0 := by simp [S,tokamakAngleClock]
  have zeroJ : 0 ∈ J := zclock 0 ▸ cover 0 origin
  let Q := fun p : Chart => (inverse p).1
  have tube : J ×ˢ ball (0 : Label) ρ ⊆ G '' U :=
    (Set.prod_mono hd (bd.trans inter_subset_left)).trans product
  have shape (p : Chart) (hp : p ∈ J ×ˢ ball 0 ρ) : inverse p = (Q p,p.2) := by
    have h : G (inverse p) = p := invFunOn_eq (tube hp)
    exact Prod.ext rfl (show (G (inverse p)).2 = p.2 from congrArg Prod.snd h)
  have inside (p : Chart) (hp : p ∈ J ×ˢ ball 0 ρ) : (Q p,p.2) ∈ U :=
    shape p hp ▸ invFunOn_mem (tube hp)
  have eqn (p : Chart) (hp : p ∈ J ×ˢ ball 0 ρ) : S (Q p,p.2) = p.1 := by
    have h := congrArg Prod.fst (invFunOn_eq (tube hp))
    change S (inverse p) = p.1 at h
    simpa only [shape p hp] using h
  have smQ (p : Chart) (hp : p ∈ J ×ˢ ball 0 ρ) : ContDiffAt ℝ ∞ Q p :=
    contDiffAt_fst.comp p (smoothInv p (tube hp))
  refine ⟨J,ρ,Q,isOpen_thickening,convexK.thickening δ,zeroJ,hρ,bd.trans inter_subset_right,
    cover,?_,?_,fun p h => (inside p h).1,eqn,smQ,?_,?_⟩
  · intro s hs
    exact congrArg Prod.fst (left (show (s,(0:Label)) ∈ U from ⟨seg hs,axis⟩))
  · intro w hw
    have eq := congrArg Prod.fst (left (show ((0:ℝ),w) ∈ U from ⟨zeroI,(bd hw).2⟩))
    change Q (S (0,w),w) = 0 at eq
    simpa only [zclock] using eq
  · intro p hp
    have it := inside p hp
    let k := fderiv ℝ Q p (1,0)
    have time : HasDerivAt (fun t => Q (t,p.2)) k p.1 :=
      ((smQ p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => (t,p.2)) p.1
        (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    have composed := (clock (Q p) p.2 it.1 it.2).2.1.comp p.1 time
    have germ : id =ᶠ[𝓝 p.1] fun t => S (Q (t,p.2),p.2) := by
      filter_upwards [isOpen_thickening.mem_nhds hp.1] with t ht using (eqn (t,p.2) ⟨ht,hp.2⟩).symm
    have prod : (v (Q p,p.2))⁻¹ * k = 1 :=
      (composed.congr_of_eventuallyEq germ).unique (hasDerivAt_id p.1)
    exact ((inv_mul_eq_one₀ (nonzero _ it)).mp prod).symm
  · intro s hs w hw
    exact congrArg Prod.fst (left (show (s,w) ∈ U from ⟨hs,(bd hw).2⟩))

/-- In the true angular chart the inverse clock solves the original generator
ODE on the entire common time interval, with the initial section at time zero. -/
theorem tokamak_clock_generator_flow_patch {Ω : Set V} {u : Field}
    {I J : Set ℝ} {D : Set Label} {a b ρ : ℝ} {Q v : Chart → ℝ}
    (inverse : TokamakClockInverse I J D v a b ρ Q)
    {P : Chart → V} (inside : MapsTo P (I ×ˢ D) Ω)
    (regular : ∀ q ∈ I ×ˢ D, ContDiffAt ℝ ∞ P q)
    (generator : ∀ q ∈ I ×ˢ D, v q • fderiv ℝ P q (1,0) = u (P q)) :
    let F := fun q : Chart => P (Q q,q.2)
    GeneratorFlowPatch Ω u J (ball 0 ρ) F ∧ (∀ w ∈ ball 0 ρ, F (0,w) = P (0,w)) ∧
      ∀ s ∈ uIcc a b, F (tokamakAngleClock v (s,0),0) = P (s,0) := by
  let arg := fun q : Chart => (Q q,q.2)
  have argIn (q : Chart) (hq : q ∈ J ×ˢ ball 0 ρ) : arg q ∈ I ×ˢ D :=
    ⟨inverse.angleIn q hq, inverse.labelsIn hq.2⟩
  have smoothArg (q : Chart) (hq : q ∈ J ×ˢ ball 0 ρ) : ContDiffAt ℝ ∞ arg q :=
    (inverse.regular q hq).prodMk contDiffAt_snd
  constructor
  · refine ⟨inverse.timeOpen,inverse.timeConvex,inverse.zeroMem,isOpen_ball,
      fun q hq => inside (argIn q hq),?_,?_⟩
    · intro q hq
      exact ((regular _ (argIn q hq)).comp q (smoothArg q hq)).of_le
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    · intro q hq
      have dp := ((regular (arg q) (argIn q hq)).differentiableAt (by simp)).hasFDerivAt
      have dq := ((inverse.regular q hq).differentiableAt (by simp)).hasFDerivAt
      have chain := dp.comp (f := arg) q (dq.prodMk hasFDerivAt_snd)
      change fderiv ℝ (P ∘ arg) q (1,0) = _
      rw [chain.fderiv]
      change fderiv ℝ P (arg q) (fderiv ℝ Q q (1,0),0) = _
      rw [inverse.velocity q hq]
      have scale : (v (Q q,q.2), (0:Label)) = v (Q q,q.2) • ((1,0) : Chart) := by simp
      rw [scale,map_smul]
      exact generator (arg q) (argIn q hq)
  · constructor
    · intro w hw
      change P (Q (0,w),w) = P (0,w)
      rw [inverse.zeroAngle w hw]
    · intro s hs
      change P (Q (tokamakAngleClock v (s,0),0),0) = P (s,0)
      rw [inverse.centerAngle s hs]

#print axioms tokamak_uniform_clock_inverse
#print axioms tokamak_clock_generator_flow_patch
end QSR.Target
