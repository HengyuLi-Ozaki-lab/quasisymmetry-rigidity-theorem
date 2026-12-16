import QSR.Release2.front_coordinates.marked_box
import QSR.Release2.front_coupling.original_phase
import QSR.Release2.front_coordinates.label_cutoff

noncomputable section
namespace QSR.FrontCoordinates.ActualChart
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontCarleman.Smooth
open QSR.FrontCutoff QSR.FrontVolume QSR.FrontBox QSR.RotationVariation QSR.FluxTransport
open Metric Set Filter
open scoped Topology ContDiff
open private label_differential from QSR.Release2.front_coordinates.transverse_coordinates

def coreCircle (F : Cyl→V) (H : ℝ→ℝ) : Set V :=
  (fun t => normalized F H (t,0)) '' Icc 0 1

/-- The two inequalities that still have to be proved for the cut physical variation. -/
def SliceSources (D : PhysicalBox) (p : Smooth) (t₀ k : ℝ) (f : Fin 3→Smooth) (v e : Smooth) : Prop :=
  ∀ t≥t₀,∀ l∈Icc D.l₀ D.l₁,
    D.slice (layerDensity t p f lapSq) l≤k*D.slice (lowerDensity t p f v+density t p (square e)) l ∧
    D.slice (cn (t^2)*density t p (square v)) l≤
      k*D.slice (lowerDensity t p f v+layerDensity t p f hessSq+density t p (square e)) l

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : Cyl→V} (c : ActualChart Ω B u p ψ y J r H F)
include c

theorem physical_slice_crossing (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {sign : ℝ} (orient : sign≠0) (ε : ℝ) :
    ∃ (D : PhysicalBox) (R L : Smooth) (O : Set V) (lam T : ℝ), D.period=1 ∧
      D.l₀= -(r/2) ∧ D.l₁=r/2 ∧ D.r₀= -(r/2) ∧ D.r₁=r/2 ∧
      (∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder) ∧
      IsOpen O ∧ coreCircle F H⊆O ∧ O⊆Ω ∧
      (∀ x∈O,R x=sign*(ψ x-ψ y) ∧ L x=totalPressure p B x-totalPressure p B y) ∧ 0<lam ∧ 1≤T ∧
      ∀ (f : Fin 3→Smooth) (v e : Smooth) (b k : ℝ), 0≤k →
        (∀ i,CS (f i) ∧ tsupport (f i).value⊆O ∩ D.image) → CS v →
        tsupport v.value⊆D.image → CS e → (∀ x,e x≠0 → tagPhase lam ε R L x≤b) →
        SliceSources D (tagPhase lam ε R L) T k f v e →
        ∀ x,b<tagPhase lam ε R L x → v x=0 ∧ ∀ i,f i x=0 := by
  let K := coreCircle F H
  let γ := fun t : ℝ => normalized F H (t,0)
  have mem {t : ℝ} (ht : t∈Icc 0 1) : (t,(0:ℝ×ℝ))∈Icc 0 1 ×ˢ ball 0 r :=
    ⟨ht,mem_ball_self c.positive⟩
  have cg : ContinuousOn γ (Icc 0 1) := fun t ht => ((c.normalized_differential (mem ht)).1.continuousAt.comp (f:=fun a : ℝ => (a,(0:ℝ×ℝ)))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have comp : IsCompact K := isCompact_Icc.image_of_continuousOn cg
  have facts (x : V) (hx : x∈K) : x∈Ω ∧ ψ x=ψ y ∧ totalPressure p B x=totalPressure p B y ∧ grad ψ x≠0 := by
    obtain ⟨t,ht,rfl⟩ := hx
    let q : Cyl := (t*H 0,0)
    have hm : q∈J ×ˢ ball 0 r := ⟨c.at_normalized_time (mem ht),mem_ball_self c.positive⟩
    have lab := c.labels q hm
    have d := label_differential c eq qs hm ((0:ℝ),(1:ℝ),0)
    change (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=(0:ℝ×ℝ) at lab
    have dn := congrArg Prod.fst d
    have one : fderiv ℝ ψ (F q) (fderiv ℝ F q (0,1,0))=1 := dn
    refine ⟨c.patch.inside q hm,sub_eq_zero.mp (congrArg Prod.fst lab),sub_eq_zero.mp (congrArg Prod.snd lab),?_⟩
    intro zero
    change grad ψ (F q)=0 at zero
    rw [←eval_grad,zero,dotProduct_zero] at one
    exact zero_ne_one one
  have ne : K.Nonempty := ⟨_,mem_image_of_mem _ ⟨le_rfl,zero_le_one⟩⟩
  have rr (x : V) (ix : x∈Ω) : ContDiffAt ℝ ∞ (fun z => sign*(ψ z-ψ y)) x :=
    contDiffAt_const.mul ((smoothAt_of_near qs.flux.smoothFlux (subset_closure ix)).sub contDiffAt_const)
  have tt (x : V) (ix : x∈Ω) : ContDiffAt ℝ ∞ (fun z => totalPressure p B z-totalPressure p B y) x := by
    have sb := smoothAt_of_near eq.smoothB (subset_closure ix)
    exact (((contDiffAt_const (c:=(2:ℝ))).mul (smoothAt_of_near eq.smoothP (subset_closure ix))).add
      ((dotCLM.contDiff.contDiffAt.comp _ sb).clm_apply sb)).sub contDiffAt_const
  obtain ⟨R,N,on,kin,no,eqr⟩ := extend_scalar_near_compact dom rr comp (fun x hx => (facts x hx).1)
  obtain ⟨L,M,om,kim,_,eql⟩ := extend_scalar_near_compact dom tt comp (fun x hx => (facts x hx).1)
  let s := R+cn ε*square L
  have vals (x : V) (hx : x∈K) : R x=0 ∧ L x=0 := by
    simp only [eqr (kin hx),eql (kim hx),(facts x hx).2.1,(facts x hx).2.2.1,sub_self,mul_zero,and_self]
  have lvl (x : V) (hx : x∈K) : s x=0 := by simp [s,square,add_val,mul_val,(vals x hx).1,(vals x hx).2]
  have reg (x : V) (hx : x∈K) : 0<gradSq s x := by
    have dψ := (smoothAt_of_near qs.flux.smoothFlux (subset_closure (facts x hx).1)).differentiableAt (by simp)
    have dr : fderiv ℝ R.value x=sign • fderiv ℝ ψ x := by
      have germ : R.value =ᶠ[𝓝 x] (fun z => sign*(ψ z-ψ y)) := (on.eventually_mem (kin hx)).mono fun z hz => eqr hz
      exact germ.fderiv_eq.trans ((dψ.hasFDerivAt.sub_const (ψ y)).const_mul sign).fderiv
    have deriv (i : Fin 3) : D i s x=sign*grad ψ x i := by
      have d : D i R x=sign*grad ψ x i := by
        change fderiv ℝ R.value x (basisVec i)=_
        rw [dr]; rfl
      simp [s,D_add,D_mul,square,D_cn,d,(vals x hx).2]
    have obs : ∃ i,grad ψ x i≠0 := by
      by_contra! allzero
      exact (facts x hx).2.2.2 (funext allzero)
    obtain ⟨i,hi⟩ := obs
    simp only [gradSq,gradProd,total_val,mul_val,deriv]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr (mul_ne_zero orient hi)⟩
  obtain ⟨lam,W,T,lp,ow,kw,tp,z⟩ := slice_tag_crossing s ne comp lvl reg
  obtain ⟨D,per,l0,l1,r0,r1,germ⟩ := c.physical_box
  refine ⟨D,R,L,(N∩M)∩W,lam,T,per,l0,l1,r0,r1,germ,(on.inter om).inter ow,subset_inter (subset_inter kin kim) kw,
    fun _ h => no h.1.1,fun _ h => ⟨eqr h.1.1,eql h.1.2⟩,lp,tp,?_⟩
  intro f v e b k kn hf hv vs he low src
  exact z D f v e b k kn (fun i => ⟨(hf i).1,fun x h => ⟨((hf i).2 h).1.2,((hf i).2 h).2⟩⟩)
    hv vs he low src

#print axioms physical_slice_crossing
end QSR.FrontCoordinates.ActualChart
