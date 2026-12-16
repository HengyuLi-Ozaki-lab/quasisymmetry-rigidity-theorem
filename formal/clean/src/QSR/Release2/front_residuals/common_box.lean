import QSR.Release2.front_residuals.restrict_box
import QSR.Release2.front_residuals.error_majorant
import QSR.Release2.front_coordinates.transverse_periodic

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontCarleman.Smooth
open QSR.FrontEntry QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart QSR.FrontBox QSR.FrontVolume
open QSR.FrontCutoff QSR.RotationVariation QSR.FluxTransport Metric Filter Set
open scoped Topology ContDiff
open private label_differential from QSR.Release2.front_coordinates.transverse_coordinates

def ClosedCell (b : ℝ) := parameterBox (Icc (-b) b) (Icc (-b) b) (Icc 0 1)

/-- This order of quantifiers allows the full Jacobian box, including its transition
region, to lie in the physical tag neighborhood and in any previously chosen source band. -/
structure CommonBox (Ω : Set V) (B : Field) (p ψ : Scalar) (y : V) (r : ℝ)
    (H : ℝ→ℝ) (F : Cyl→V) (sign ε cap : ℝ) where
  D : PhysicalBox
  b : ℝ
  pos : 0<b
  small : b<cap
  original : 2*b≤r
  period : D.period=1
  lengths : D.l₀= -b ∧ D.l₁=b ∧ D.r₀= -b ∧ D.r₁=b
  germ : ∀ x∈ClosedCell b,D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder
  R : Smooth
  L : Smooth
  O : Set V
  lam : ℝ
  t₀ : ℝ
  lp : 0<lam
  tp : 1≤t₀
  op : IsOpen O
  core : coreCircle F H⊆O
  inside : O⊆Ω
  trueTags : ∀ x∈O,R x=sign*(ψ x-ψ y) ∧ L x=totalPressure p B x-totalPressure p B y
  positions : ∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℝ×ℝ) b,
    periodicPosition F H q∈O ∧ R (periodicPosition F H q)=sign*q.2.1 ∧ L (periodicPosition F H q)=q.2.2
  crossing : ∀ (f : Fin 3→Smooth) (v e : Smooth) (cut k : ℝ),0≤k →
    (∀ i,(f i).CS ∧ tsupport (f i).value⊆O ∩ D.image) → v.CS → tsupport v.value⊆D.image → e.CS →
    (∀ x,e x≠0 → tagPhase lam ε R L x≤cut) → SliceSources D (tagPhase lam ε R L) t₀ k f v e →
    ∀ x,cut<tagPhase lam ε R L x → v x=0 ∧ ∀ i,f i x=0

theorem common_box_exists {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (c : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {cap sign ε : ℝ} (capPos : 0<cap) (orient : sign≠0) :
    Nonempty (CommonBox Ω B p ψ y r H F sign ε cap) := by
  obtain ⟨_,R,L,N,_,_,_,_,_,_,_,_,on,kin,sub,realTags,_⟩ := c.physical_slice_crossing dom eq qs orient ε
  let E := periodicPosition F H
  let K := coreCircle F H
  let s := R+cn ε*square L
  have mem (t : ℝ) (ht : t∈Icc 0 1) : (t,(0:ℝ×ℝ))∈Icc 0 1 ×ˢ ball 0 r := ⟨ht,mem_ball_self c.positive⟩
  have su (x : V) (ix : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure ix)).of_le
    (show (1:WithTop ℕ∞)≤∞ by simp)
  have sr : ContDiffOn ℝ ∞ (fun w : ℝ×ℝ => H w.1) (ball 0 r) :=
    fun _ hw => (c.return_smoothAt hw).contDiffWithinAt
  obtain ⟨_,_,germs,_⟩ := QSR.FrontPeriodic.normalized_flow_extension c.patch su c.smooth sr c.returns
  have closed (q : Cyl) (h : q∈Icc 0 1 ×ˢ ball (0:ℝ×ℝ) r) : E q=normalized F H q := (germs q h).1.self_of_nhds
  have ne : K.Nonempty := ⟨_,mem_image_of_mem _ ⟨le_rfl,zero_le_one⟩⟩
  have ck : IsCompact K := isCompact_Icc.image_of_continuousOn fun t ht =>
    ((c.normalized_differential (mem t ht)).1.continuousAt.comp (f:=fun t : ℝ => (t,(0:ℝ×ℝ)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have facts (x : V) (hx : x∈K) : R x=0 ∧ L x=0 ∧ grad ψ x≠0 := by
    obtain ⟨t,ht,rfl⟩ := hx
    let q : Cyl := (t*H 0,0)
    have qm : q∈J ×ˢ ball 0 r := ⟨c.at_normalized_time (mem t ht),mem_ball_self c.positive⟩
    have tr := realTags _ (kin (mem_image_of_mem _ ht))
    have lab := c.labels q qm
    change (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=(0:ℝ×ℝ) at lab
    have lv : ψ (F q)-ψ y=0 := congrArg Prod.fst lab
    have tv : totalPressure p B (F q)-totalPressure p B y=0 := congrArg Prod.snd lab
    refine ⟨tr.1.trans (by change sign*(ψ (F q)-ψ y)=0; rw [lv,mul_zero]),tr.2.trans tv,?_⟩
    have df := label_differential c eq qs qm ((0:ℝ),1,0)
    have one : fderiv ℝ ψ (F q) (fderiv ℝ F q (0,1,0))=1 := congrArg Prod.fst df
    intro z
    change grad ψ (F q)=0 at z
    rw [←eval_grad,z,dotProduct_zero] at one; exact zero_ne_one one
  have lv (x : V) (hx : x∈K) : s x=0 := by simp [s,square,add_val,mul_val,(facts x hx).1,(facts x hx).2.1]
  have reg (x : V) (hx : x∈K) : 0<gradSq s x := by
    have ip := sub (kin hx)
    have dψ := (smoothAt_of_near qs.flux.smoothFlux (subset_closure ip)).differentiableAt (by simp)
    have gg : R.value =ᶠ[𝓝 x] (fun z => sign*(ψ z-ψ y)) := (on.eventually_mem (kin hx)).mono (fun z hz => (realTags z hz).1)
    have dr := gg.fderiv_eq (𝕜:=ℝ) |>.trans ((dψ.hasFDerivAt.sub_const (ψ y)).const_mul sign).fderiv
    have deriv (i : Fin 3) : D i s x=sign*grad ψ x i := by
      have d : D i R x=sign*grad ψ x i := by change fderiv ℝ R.value x _=_; rw [dr]; rfl
      simp [s,square,D_add,D_mul,D_cn,d,(facts x hx).2.1]
    have obs : ∃ i,grad ψ x i≠0 := by
      by_contra! allzero
      exact (facts x hx).2.2 (funext allzero)
    obtain ⟨i,hi⟩ := obs
    simp only [gradSq,gradProd,total_val,mul_val,deriv]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr (mul_ne_zero orient hi)⟩
  obtain ⟨lam,W,t₀,lp,ow,kw,tp,mark⟩ := slice_tag_crossing s ne ck lv reg
  let O := N∩W
  have op : IsOpen O := on.inter ow
  have ko : K⊆O := subset_inter kin kw
  have near : Icc (0:ℝ) 1 ×ˢ ({0}:Set (ℝ×ℝ)) ⊆ interior (E ⁻¹' O) := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    obtain rfl : w=0 := hw
    have m : (0:ℝ×ℝ)∈ball 0 r := mem_ball_self c.positive
    have co : E (t,0)∈O := (closed _ (mem t ht)).symm ▸ ko (mem_image_of_mem _ ht)
    exact mem_interior_iff_mem_nhds.mpr ((c.periodic_fields dom eq qs (q:=(t,0)) m).2.1.continuousAt.preimage_mem_nhds (op.mem_nhds co))
  obtain ⟨I,A,_,oa,ti,ta,cover⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior near
  obtain ⟨d,dp,small⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds (ta (mem_singleton _)))
  let b := min cap (min d r)/4
  have bp : 0<b := div_pos (lt_min capPos (lt_min dp c.positive)) (by norm_num)
  have bc : b<cap := by dsimp [b]; linarith [min_le_left cap (min d r)]
  have bd : b<d := by dsimp [b]; linarith [(min_le_right cap (min d r)).trans (min_le_left d r)]
  have br : 2*b≤r := by dsimp [b]; linarith [(min_le_right cap (min d r)).trans (min_le_right d r),c.positive]
  have c' := c.restrict_radius (show 0<2*b by positivity) br
  obtain ⟨D,per,l0,l1,r0,r1,germ⟩ := c'.physical_box
  have half : 2*b/2=b := by ring
  rw [half] at l0 l1 r0 r1 germ
  refine ⟨⟨D,b,bp,bc,br,per,⟨l0,l1,r0,r1⟩,germ,R,L,O,lam,t₀,lp,tp,op,ko,fun _ h => sub h.1,
    fun x h => realTags x h.1,?_,?_⟩⟩
  · intro q h
    have qo : E q∈O := interior_subset (s:=E ⁻¹' O) (cover ⟨ti h.1,small (closedBall_subset_ball bd h.2)⟩)
    have wr : q.2∈ball (0:ℝ×ℝ) r := closedBall_subset_ball (by linarith) h.2
    have lab := (c.periodic_fields dom eq qs (q:=q) wr).2.2.1
    obtain ⟨tr,tl⟩ := realTags (E q) qo.1
    exact ⟨qo,tr.trans (congrArg (sign*·) (congrArg Prod.fst lab)),tl.trans (congrArg Prod.snd lab)⟩
  · intro f v e cut k kn hf hv vs he low src
    exact mark D f v e cut k kn (fun i => ⟨(hf i).1,fun x h => ⟨((hf i).2 h).1.2,((hf i).2 h).2⟩⟩) hv vs he low src

#print axioms common_box_exists
end QSR.FrontResidual
