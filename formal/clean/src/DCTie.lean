import DCCut
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet QSR.Target
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.Current
open QSR.Weighted QSR.Collar QSR.GradedFront QSR.OuterPairing QSR.FrontCramer
open MeasureTheory Set Filter Metric Matrix QSR.Source QSR.Slice
open scoped ContDiff Topology
set_option maxHeartbeats 1400000

theorem enlarge {k j t x d g : ℝ} (h : k ≤ j) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (a : RadialData k t x d g) : RadialData j t x d g := by
  obtain ⟨m,C,R,l,ρ,δ,S,mp,ht,rp,hd,hs,hr,jac,eq,det,u,v⟩ := a
  exact ⟨m,C,R,l,ρ,δ,S,mp,ht,rp,hd,hs,hr,jac,eq,det,
    u.trans (mul_le_mul_of_nonneg_right h hx),v.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity))⟩

theorem fitted {k j t x d s g : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hg : 0 ≤ g) (z : t*x ≤ j*(s+1) ∧ g ≤ t*j*(s+1))
    (fit : AngularData k x d ∨ RadialData k t x d g) :
    SliceData (max k j) t x d s := by
  have u : 0 ≤ s+1 := by positivity
  refine ⟨z.1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) u),?_⟩
  rcases fit with ⟨m,K,T,L,ν,l,mp,b,rest⟩|a
  · exact .inl ⟨m,K,T,L,ν,l,mp,b.trans (le_max_left ..),rest⟩
  · exact .inr ⟨g,z.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right ..) ht) u),enlarge (le_max_left ..) hx hg a⟩

variable {Ω L : Set V} {B U : Target.Field} {p ψ : Scalar} {a o w : V}

theorem integral_ready (k : IsCompact L) (inΩ : L ⊆ Ω) (he : Equilibrium Ω B p)
    (hf : Flux Ω B p ψ) (a o : V) (χ q : Smooth) (b t : ℝ) :
    IntegrableOn (Weighted.density (tag q b) χ.value (source a o B p) t) L volume ∧
    IntegrableOn (Weighted.density (tag q b) χ.value (amp B p a o) t) L volume ∧
    IntegrableOn (Weighted.density (tag q b) χ.value (act (K a o) ψ) t) L volume := by
  have good (f : Scalar) (ct : ∀ x ∈ L, ContinuousAt f x) :
      IntegrableOn (Weighted.density (tag q b) χ.value f t) L volume := by
    refine ContinuousOn.integrableOn_compact k ?_
    intro x hx
    have u : ContinuousAt q.value x := q.regular.continuous.continuousAt
    have cφ : ContinuousAt (tag q b) x := continuousAt_const.mul (u.sub continuousAt_const)
    apply ContinuousAt.continuousWithinAt
    have ctg : ContinuousAt (fun y => t*tag q b y) x := continuousAt_const.mul cφ
    have ex : ContinuousAt (fun y => Real.exp (t*tag q b y)) x := Real.continuous_exp.continuousAt.comp ctg
    exact (ex.mul (χ.regular.continuous.continuousAt.pow 2)).mul
      ((ct x hx).pow 2)
  refine ⟨good _ ?_,good _ ?_, good _ ?_⟩
  · intro x hx
    let W := corrected (K a o) B p
    have h := smooth_corrected he a o (inΩ hx)
    have d (i : Idx) : ContinuousAt (fun y => fieldJet W y i i) x :=
      (continuous_apply i).continuousAt.comp
        ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
    have tr : ContinuousAt (fun y => (fieldJet W y).trace) x := by
      simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three]
      exact ((d 0).add (d 1)).add (d 2)
    exact tr.norm.add (current_smoothAt h).continuousAt.norm
  · exact fun x hx => (smooth_corrected he a o (inΩ hx)).continuousAt.norm
  · intro x hx
    have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
    exact (((smoothAt_of_near hf.smoothFlux (subset_closure (inΩ hx))).fderiv_right
      (m:=∞) (by simp)).clm_apply sk.contDiffAt).continuousAt

/-- An actual collar and transport representation. No estimates with a
positive power of t on the left are required. -/
def Geometry (Ω W : Set V) (B : Target.Field) (p ψ : Scalar) (a o w : V) (e : ℝ) : Prop :=
  ∀ (q : Smooth) (Z : Set V) (l : ℝ), IsOpen Z → level Ω ψ w ⊆ Z →
    0<l → (∀ x ∈ Z, q x = Real.exp (-l*(e*(ψ x-ψ w)))) →
    ∃ (L N : Set V) (χ : Smooth) (b η k : ℝ),
      L ⊆ W ∧ L ⊆ Z ∧ IsCompact L ∧ IsOpen N ∧ w ∈ N ∧ N ⊆ L ∧ 0 < η ∧ 1 ≤ k ∧
      (∀ y ∈ N, χ y = 1 ∧ η ≤ tag q b y) ∧
      Small L χ ∧
      (∀ x ∈ L, b < q x → (χ.value =ᶠ[𝓝 x] fun _ => χ x) ∨
        (corrected (K a o) B p =ᶠ[𝓝 x] 0)) ∧
      ∀ cut : Cut L (corrected (K a o) B p) χ q b, ∀ᶠ t in atTop,
        let x := energy volume L (tag q b) χ.value (amp B p a o) t
        let d := energy volume L (tag q b) χ.value (act (K a o) ψ) t
        AngularData k x d ∨ RadialData k t x d (slopeEnergy t cut)

def GeometryInput : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → ∀ α w, LowerSide Ω B ψ a o α w →
      flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
      ∀ (c : ℝ) (W : Set V), 1 ≤ c → IsOpen W → level Ω ψ w ⊆ W →
        (∀ y ∈ W, Controlled Ω B p ψ c y) →
        ∃ e : ℝ, e ≠ 0 ∧ Geometry Ω W B p ψ a o w e

theorem sliceInput_of_geometry (h : GeometryInput) : SliceInput := by
  intro Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl
  obtain ⟨e,en,geo⟩ := h Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl
  obtain ⟨q,Z,l,T,op,inc,inside,lp,_,phase,bd⟩ :=
    physical_phase ho hq.flux side.inside side.regular en
  obtain ⟨L,N,χ,b,η,k,lw,lz,compact,nop,wn,nl,ep,kp,inner,sm,out,fit⟩ :=
    geo q Z l op inc lp phase
  have il := lz.trans inside
  let cut : Cut L (corrected (K a o) B p) χ q b :=
    ⟨sm,fun _ hy => smooth_corrected he a o (il hy),out⟩
  obtain ⟨A,ha,fb⟩ := bd L compact lz
  obtain ⟨C,_,est⟩ := cut.coupled compact ha fb
  refine ⟨L,N,tag q b,χ.value,η,max k C,lw,compact.measurableSet,nop,wn,nl,ep,
    kp.trans (le_max_left ..),inner,?_⟩
  filter_upwards [fit cut,eventually_ge_atTop (max T 1)] with t f ht
  obtain ⟨is,ix,id⟩ := integral_ready compact il he hq.flux a o χ q b t
  have gp : 0 ≤ slopeEnergy t cut := mul_nonneg (factor_pos ..).le
    (Finset.sum_nonneg fun _ _ => sumPos ..)
  have tp : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 1) ((le_max_right ..).trans ht)
  exact ⟨is,ix,id,fitted tp (energy_nonneg t) (energy_nonneg t) gp (est t ht is ix) f⟩

end QSR.DC
