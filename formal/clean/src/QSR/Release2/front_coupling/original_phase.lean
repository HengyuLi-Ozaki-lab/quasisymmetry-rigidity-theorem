import QSR.Release2.front_coupling.common_phase
import QSR.Release2.front_coupling.marked_period
import QSR.Release2.front_coupling.marked_rotation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A physical common phase from the unextended original flux and pressure. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.Rotation QSR.RotationVariation QSR.FrontMark
open Smooth Set Filter Matrix
open scoped Topology ContDiff Manifold

def physicalTag (ψ T : Scalar) (y : V) (e : ℝ) : Scalar :=
  fun x => ψ x-ψ y+e*(T x-T y)^2

def rotationCircle (a o y : V) : Set V :=
  (fun t => rotate a o t y) '' Icc 0 (2*Real.pi/Real.sqrt (a ⬝ᵥ a))

/-- Use a scalar smooth on the physical interior, with a genuine neighborhood of
agreement. Exterior irregularity of the supplied function does not enter the estimate. -/
theorem extend_scalar_near_compact {Ω S : Set V} (dom : Domain Ω) {f : Scalar}
    (smooth : ∀ x∈Ω,ContDiffAt ℝ ∞ f x) (comp : IsCompact S) (inside : S⊆Ω) :
    ∃ (g : Smooth) (O : Set V), IsOpen O ∧ S⊆O ∧ O⊆Ω ∧ EqOn g.value f O := by
  have dis : Disjoint Ωᶜ S := disjoint_left.mpr fun _ hx hs => hx (inside hs)
  obtain ⟨χ,h0,h1,_⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,V) dom.isOpen.isClosed_compl comp.isClosed dis
  let G := fun x : V => χ x*f x
  have zero {x : V} (hx : x∉Ω) : G =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp h0 x hx] with z hz
    simp [G,hz]
  have sg : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x∈Ω
    · exact χ.contMDiff.contDiff.contDiffAt.mul (smooth x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (zero hx)
  use ⟨G,sg⟩, Ω ∩ interior {x | χ x=1}
  refine ⟨dom.isOpen.inter isOpen_interior,fun x hx => ⟨inside hx,mem_interior_iff_mem_nhds.mpr ?_⟩,
    inter_subset_left,?_⟩
  · exact eventually_nhdsSet_iff_forall.mp h1 x hx
  · intro x hx
    have one : χ x=1 := interior_subset (s:={z : V | χ z=1}) hx.2
    change χ x*f x=f x
    rw [one,one_mul]

theorem original_circle_phase {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (e : ℝ) :
    ∃ (s : Smooth) (O : Set V) (lam C T₀ : ℝ), IsOpen O ∧ rotationCircle a o y⊆O ∧ O⊆Ω ∧
      EqOn s.value (physicalTag ψ (totalPressure p B) y e) O ∧ 0<lam ∧ 0<C ∧ 1≤T₀ ∧
      (∀ x∈O, 1/2<expScale (-lam) s x ∧ expScale (-lam) s x<2) ∧
      ∀ (f : Smooth), CS f → tsupport f.value⊆O → ∀ t≥T₀, let φ := expScale (-lam) s
        t^3*weighted t φ (square f)+t*weighted t φ (gradSq f)+t⁻¹*weighted t φ (hessSq f)≤
          C*weighted t φ (square (lap f)) := by
  let T := totalPressure p B
  let tag := physicalTag ψ T y e
  let K₀ := rotationCircle a o y
  have data := front_rotation_data dom eq qs (a:=a) (o:=o) axisValue iy pos covered
  have facts (x : V) (hx : x∈K₀) : x∈Ω ∧ ψ x=ψ y ∧ T x=T y := by
    obtain ⟨t,_,rfl⟩ := hx
    obtain ⟨P,pr⟩ := qs.flux.pressureProfile
    refine ⟨(data t).1,(data t).2.1,?_⟩
    change 2*p _+(B _ ⬝ᵥ B _)=2*p y+(B y ⬝ᵥ B y)
    rw [pr _ (subset_closure (data t).1),pr y (subset_closure iy),(data t).2.1,
      (data t).2.2.1,(tokamakTurn_rigid a t).1]
  have st (x : V) (ix : x∈Ω) : ContDiffAt ℝ ∞ T x := by
    have sb := smoothAt_of_near eq.smoothB (subset_closure ix)
    exact ((contDiffAt_const (c:=(2:ℝ))).mul (smoothAt_of_near eq.smoothP (subset_closure ix))).add
      ((dotCLM.contDiff.contDiffAt.comp _ sb).clm_apply sb)
  have ss (x : V) (ix : x∈Ω) := smoothAt_of_near qs.flux.smoothFlux (subset_closure ix)
  have sf (x : V) (ix : x∈Ω) : ContDiffAt ℝ ∞ tag x :=
    ((ss x ix).sub contDiffAt_const).add (contDiffAt_const.mul (((st x ix).sub contDiffAt_const).pow 2))
  have rc : ContDiff ℝ ∞ (fun t => rotate a o t y) :=
    contDiff_const.add ((tokamakTurn_smooth a).clm_apply contDiff_const)
  have compact : IsCompact K₀ := isCompact_Icc.image rc.continuous
  obtain ⟨s,O,op,inc,ins,agree⟩ := extend_scalar_near_compact dom sf compact (fun x hx => (facts x hx).1)
  have lev (x : V) (hx : x∈K₀) : s x=0 := by
    rw [agree (inc hx)]; simp [tag,physicalTag,(facts x hx).2.1,(facts x hx).2.2]
  have reg (x : V) (hx : x∈K₀) : 0<gradSq s x := by
    obtain ⟨ix,vl,tl⟩ := facts x hx
    have hs := (ss x ix).differentiableAt (by simp)
    have dt := (st x ix).differentiableAt (by simp)
    have dd := dt.hasFDerivAt.sub_const (T y)
    have df := (hs.hasFDerivAt.sub_const (ψ y)).add ((dd.mul dd).const_mul e)
    have germ : s.value =ᶠ[𝓝 x] tag := op.eventually_mem (inc hx) |>.mono fun _ hz => agree hz
    have same : fderiv ℝ s.value x=fderiv ℝ ψ x := by
      rw [germ.fderiv_eq]
      change fderiv ℝ (fun z => ψ z-ψ y+e*(T z-T y)^2) x=_
      simpa [tl,pow_two] using df.fderiv
    have nz : grad ψ x≠0 := fun z => (sub_ne_zero.mp (abs_pos.mp pos)) (vl.symm.trans (axisValue x (subset_closure ix) z))
    have some : ∃ i,grad ψ x i≠0 := by
      by_contra! allzero
      exact nz (funext allzero)
    obtain ⟨i,hi⟩ := some
    have di (j : Fin 3) : D j s x=grad ψ x j := by
      change fderiv ℝ s.value x (basisVec j)=_; rw [same]; rfl
    simp only [gradSq,gradProd,total_val,mul_val,di]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  have ne : K₀.Nonempty := ⟨_,mem_image_of_mem _ ⟨le_rfl,(turn_period a ax).1.le⟩⟩
  obtain ⟨lam,W,C,T₀,lp,ow,iw,cp,tp,scale,bound⟩ := common_physical_phase s ne compact lev reg
  exact ⟨s,O∩W,lam,C,T₀,op.inter ow,subset_inter inc iw,fun _ h => ins h.1,
    fun _ h => agree h.1,lp,cp,tp,fun _ h => scale _ h.2,
    fun f hf supp => bound f hf (supp.trans inter_subset_right)⟩

#print axioms original_circle_phase
end QSR.FrontCarleman
