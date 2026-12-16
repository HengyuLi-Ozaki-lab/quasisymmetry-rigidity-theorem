import QSR.Release2.circle_front_linear.transport_flow
import QSR.Release2.circle_front_linear.smooth_coefficients
import QSR.Release2.circle_front_linear.wiener_physical

/-! Periodic Euclidean transport conserves normalized Haar mean by integration of a spatial
divergence. No change-of-variables or flow measure-preservation hypothesis is used. -/
noncomputable section
namespace QSR.MagneticWiener
open QSR.MagneticFlow Complex UnitAddTorus MeasureTheory Set Filter
open scoped Topology ContDiff
open private physicalPoint_openQuotient realLine realLine_deriv realLine_zero axisVector compact_integrable
  from QSR.Release2.circle_front_linear.smooth_coefficients
attribute [local instance] Real.fact_zero_lt_one
local instance release2_circle_front_linear_mean_pullback_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance release2_circle_front_linear_mean_pullback_2 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def representative (p : Torus) : PhysicalSpace := (physicalPoint_onto p).choose
private theorem repr_spec (p : Torus) : physicalPoint (representative p)=p := (physicalPoint_onto p).choose_spec

/-- A periodic function on physical cover coordinates, expressed independently of the choice of lift. -/
def CoverPeriodic {E : Type*} (f : PhysicalSpace → E) : Prop :=
  ∀ x y, physicalPoint x=physicalPoint y → f x=f y

private theorem repr_value {E : Type*} {f : PhysicalSpace → E} (p : CoverPeriodic f) (x : PhysicalSpace) :
    f (representative (physicalPoint x))=f x := p _ x (repr_spec _)

private theorem descended_continuous {E : Type*} [TopologicalSpace E] {f : PhysicalSpace → E}
    (per : CoverPeriodic f) (cont : Continuous f) : Continuous (fun p => f (representative p)) := by
  apply physicalPoint_openQuotient.isQuotientMap.continuous_iff.mpr
  simpa only [Function.comp_def,repr_value per] using cont

private theorem descended_joint_continuous {E : Type*} [TopologicalSpace E] {f : ℝ × PhysicalSpace → E}
    (per : ∀ t, CoverPeriodic (fun x => f (t,x))) (cont : Continuous f) :
    Continuous (fun z : ℝ × Torus => f (z.1, representative z.2)) := by
  let π : ℝ × PhysicalSpace → ℝ × Torus := Prod.map id physicalPoint
  have isquot : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap physicalPoint_openQuotient
  apply isquot.isQuotientMap.continuous_iff.mpr
  have eqn : (fun z : ℝ × Torus => f (z.1,representative z.2)) ∘ π=f := by
    funext z
    exact repr_value (per z.1) z.2
  rwa [eqn]

private theorem coord_expansion (L : PhysicalSpace →L[ℝ] ℝ) (u : PhysicalSpace) :
    L u=∑ i : Fin 3, L (basisDirection i)*u i := by
  have expand : (∑ i : Fin 3, u i • basisDirection i)=u := by
    funext j
    simp [basisDirection,Finset.sum_apply,Pi.single_apply,smul_ite]
  conv_lhs => rw [←expand]
  simp [map_sum,mul_comm]

/-- The integral of Y(u) vanishes for any two smooth periodic Euclidean inputs with div Y=0. -/
theorem integral_transport_zero (u : PhysicalSpace → ℝ) (Y : PhysicalSpace → PhysicalSpace)
    (su : ContDiff ℝ ∞ u) (sY : ContDiff ℝ ∞ Y)
    (pu : CoverPeriodic u) (pY : CoverPeriodic Y) (div : ∀ x, physicalDivergence Y x=0) :
    (∫ p : Torus, ((fderiv ℝ u (representative p) (Y (representative p)):ℝ):ℂ))=0 := by
  let raw := fun (i : Fin 3) (x : PhysicalSpace) => ((u x*Y x i:ℝ):ℂ)
  have smooth (i : Fin 3) : ContDiff ℝ ∞ (raw i) :=
    Complex.ofRealCLM.contDiff.comp (su.mul ((contDiff_apply ℝ ℝ i).comp sY))
  have per (i : Fin 3) : CoverPeriodic (raw i) := by
    intro x y h
    dsimp [raw]
    rw [pu x y h,pY x y h]
  let flux := fun i => (⟨fun p => raw i (representative p), descended_continuous (per i) (smooth i).continuous⟩ :
    C(Torus,ℂ))
  have lifted (i : Fin 3) (x : PhysicalSpace) : flux i (physicalPoint x)=raw i x := repr_value (per i) x
  have sm (i : Fin 3) : PhysicalSmooth (flux i) := by
    change ContDiff ℝ ∞ (fun x => flux i (physicalPoint x))
    simpa only [lifted] using smooth i
  choose g dg _ using fun i => physicalSmooth_exists_partial (sm i) i
  have sameBasis (i : Fin 3) : axisVector i=basisDirection i := by
    funext j
    simp [axisVector,basisDirection,Pi.single_apply]
  have gval (i : Fin 3) (x : PhysicalSpace) :
      g i (physicalPoint x)=((fderiv ℝ u x (basisDirection i)*Y x i+
        u x*fderiv ℝ Y x (basisDirection i) i:ℝ):ℂ) := by
    have comp : HasDerivAt (fun t => Y (realLine x i t) i) (fderiv ℝ Y x (basisDirection i) i) 0 := by
      have h := ((ContinuousLinearMap.proj (R:=ℝ) i).hasFDerivAt.comp _ (sY.differentiable (by simp) x).hasFDerivAt)
      rw [←realLine_zero x i] at h
      simpa only [realLine_zero,sameBasis] using h.comp_hasDerivAt (0:ℝ) (realLine_deriv x i 0)
    have uf : HasDerivAt (fun t => u (realLine x i t)) (fderiv ℝ u x (basisDirection i)) 0 := by
      have h := (su.differentiable (by simp) (realLine x i 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
        (realLine_deriv x i 0)
      simpa only [realLine_zero,sameBasis] using h
    have actual := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (uf.mul comp)
    have known := dg i x 0
    change HasDerivAt (fun t => flux i (physicalPoint (realLine x i t))) (g i (physicalPoint (realLine x i 0))) 0 at known
    simp_rw [lifted,realLine_zero] at known
    simpa only [realLine_zero] using known.unique actual
  have add (x : PhysicalSpace) : (∑ i : Fin 3, g i (physicalPoint x))=((fderiv ℝ u x (Y x):ℝ):ℂ) := by
    simp only [gval,←Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←coord_expansion]
    have dz : ∑ i : Fin 3, fderiv ℝ Y x (basisDirection i) i=0 := by
      simpa [Fin.sum_univ_three,physicalDivergence] using div x
    rw [dz,mul_zero,add_zero]
  have formula (p : Torus) := add (representative p)
  simp only [repr_spec] at formula
  simp_rw [←formula]
  rw [integral_finset_sum _ (fun i _ => compact_integrable (g i))]
  simp only [integral_physical_partial (dg _),Finset.sum_const_zero]

private theorem time_mean_derivative (u : ℝ × PhysicalSpace → ℝ) (su : ContDiff ℝ ∞ u)
    (per : ∀ t, CoverPeriodic (fun x => u (t,x))) (t : ℝ) :
    HasDerivAt (fun s => ∫ p : Torus, ((u (s,representative p):ℝ):ℂ))
      (∫ p : Torus, ((fderiv ℝ u (t,representative p) (1,0):ℝ):ℂ)) t := by
  let d := fun z : ℝ × PhysicalSpace => fderiv ℝ u z (1,0)
  have sd : ContDiff ℝ ∞ d := (su.contDiff_fderiv_apply (m:=∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have eqn (s : ℝ) (x : PhysicalSpace) : HasDerivAt (fun j => u (j,x)) (d (s,x)) s :=
    (su.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have pd (s : ℝ) : CoverPeriodic (fun x => d (s,x)) := by
    intro x y hh
    have e : (fun j => u (j,x))=(fun j => u (j,y)) := funext fun j => per j x y hh
    have h := eqn s x
    rw [e] at h
    exact h.unique (eqn s y)
  have cd := Complex.continuous_ofReal.comp (descended_joint_continuous pd sd.continuous)
  let dT := fun (s : ℝ) (p : Torus) => ((d (s,representative p):ℝ):ℂ)
  have cD (s : ℝ) : Continuous (dT s) := cd.comp (continuous_const.prodMk continuous_id)
  have cU (s : ℝ) : Continuous (fun p => ((u (s,representative p):ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (descended_continuous (per s) (su.continuous.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨C,bound⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X:=Torus))).exists_bound_of_continuousOn cd.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun s p => ((u (s,representative p):ℝ):ℂ)) (F':=dT) (bound:=fun _ => C)
    (x₀:=t) (zero_lt_one : (0:ℝ)<1) (Eventually.of_forall fun s => (cU s).aestronglyMeasurable)
    (compact_integrable ⟨_,cU t⟩) (cD t).aestronglyMeasurable
    (ae_of_all _ fun p s hs => bound (s,p) ⟨Metric.ball_subset_closedBall hs,mem_univ _⟩)
    (integrable_const _) (ae_of_all _ fun p s _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (eqn s (representative p)))).2

private theorem same_shift {x y : PhysicalSpace} (same : physicalPoint x=physicalPoint y) (z : PhysicalSpace) :
    physicalPoint (z+(y-x))=physicalPoint z := by
  funext j
  have h := congrFun same j
  change ((x j/(2*Real.pi):ℝ):UnitAddCircle)=((y j/(2*Real.pi):ℝ):UnitAddCircle) at h
  change (((z j+(y j-x j))/(2*Real.pi):ℝ):UnitAddCircle)=((z j/(2*Real.pi):ℝ):UnitAddCircle)
  rw [add_div,sub_div]
  simp [AddCircle.coe_add,AddCircle.coe_sub,h]

/-- Periodicity of the Euclidean vector field forces equivariance of its actual flow;
the periods of the flow are conclusions of uniqueness for the ODE. -/
theorem smooth_flow_respects_lifts {η : ℝ × PhysicalSpace → PhysicalSpace} {Y : PhysicalSpace → PhysicalSpace}
    (flow : SmoothFlow Y η) (sy : ContDiff ℝ ∞ Y) (py : CoverPeriodic Y)
    (t : ℝ) (x y : PhysicalSpace) (same : physicalPoint x=physicalPoint y) :
    η (t,y)=η (t,x)+(y-x) := by
  let f := fun s : ℝ => η (s,y)
  let g := fun s : ℝ => η (s,x)+(y-x)
  have hf (s : ℝ) : HasDerivAt f (Y (f s)) s := flow.ode y s
  have hg (s : ℝ) : HasDerivAt g (Y (g s)) s := by
    rw [show Y (g s)=Y (η (s,x)) from py _ _ (same_shift same _)]
    exact (flow.ode x s).add_const _
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have closed : IsClosed {s | f s=g s} := isClosed_eq cf cg
  have opened : IsOpen {s | f s=g s} := by
    apply isOpen_iff_mem_nhds.mpr
    intro s equal
    change f s=g s at equal
    obtain ⟨K,U,near,lip⟩ := ((sy.of_le (m:=1) (by simp)).contDiffAt (x:=f s)).exists_lipschitzOnWith
    have gf : U ∈ 𝓝 (g s) := equal ▸ near
    have nearf : ∀ᶠ j in 𝓝 s, f j∈U := cf.continuousAt.preimage_mem_nhds near
    have nearg : ∀ᶠ j in 𝓝 s, g j∈U := cg.continuousAt.preimage_mem_nhds gf
    exact ODE_solution_unique_of_eventually (v:=fun _ => Y) (s:=fun _ => U) (K:=K)
      (Eventually.of_forall fun _ => lip)
      (nearf.mono fun j hj => ⟨hf j,hj⟩)
      (nearg.mono fun j hj => ⟨hg j,hj⟩) equal
  have nonempty : {s | f s=g s}.Nonempty := ⟨0,by simp [f,g,flow.initial]⟩
  exact (show t ∈ {s | f s=g s} from (IsClopen.eq_univ ⟨closed,opened⟩ nonempty).symm ▸ mem_univ t)

theorem smooth_flow_scalar_mean {η : ℝ × PhysicalSpace → PhysicalSpace} {Y : PhysicalSpace → PhysicalSpace}
    (flow : SmoothFlow Y η) (sy : ContDiff ℝ ∞ Y) (py : CoverPeriodic Y)
    (div : ∀ x, physicalDivergence Y x=0) (f : PhysicalSpace → ℝ)
    (sf : ContDiff ℝ ∞ f) (pf : CoverPeriodic f) (t : ℝ) :
    (∫ p : Torus, ((f (η (t,representative p)):ℝ):ℂ))=∫ p : Torus, ((f (representative p):ℝ):ℂ) := by
  let u : ℝ × PhysicalSpace → ℝ := f ∘ η
  have su : ContDiff ℝ ∞ u := sf.comp flow.smooth
  have per (s : ℝ) : CoverPeriodic (fun x => u (s,x)) := by
    intro x y h
    apply pf
    rw [smooth_flow_respects_lifts flow sy py s x y h,same_shift h]
  have du (s : ℝ) (x : PhysicalSpace) :
      fderiv ℝ u (s,x) (1,0)=fderiv ℝ (fun j => u (s,j)) x (Y x) := by
    exact ((su.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))).unique
      (derivative_of_pullback flow sy (sf.differentiable (by simp)) s x)
  have derivative (s : ℝ) : HasDerivAt (fun r => ∫ p : Torus, ((u (r,representative p):ℝ):ℂ)) 0 s := by
    have d := time_mean_derivative u su per s
    simp_rw [du] at d
    rw [integral_transport_zero (fun j => u (s,j)) Y (su.comp (contDiff_const.prodMk contDiff_id)) sy (per s) py div] at d
    exact d
  have eqn := is_const_of_deriv_eq_zero (fun r => (derivative r).differentiableAt) (fun r => (derivative r).deriv) t 0
  simpa only [u,Function.comp_apply,flow.initial] using eqn

/-- Conservation of the three-component physical mean from div Y=0 and the genuine smooth
periodic vector fields; no independent bound on the time derivative, compact majorant, periodicity of η,
Jacobian determinant, transported-measure certificate or Fourier data is required as an extra input. -/
theorem actual_flow_preserves_physicalMean {η : ℝ × PhysicalSpace → PhysicalSpace} {Y : PhysicalSpace → PhysicalSpace}
    (flow : SmoothFlow Y η) (sy : ContDiff ℝ ∞ Y) (py : CoverPeriodic Y)
    (div : ∀ x, physicalDivergence Y x=0) (B : PhysicalSpace → PhysicalSpace)
    (sB : ContDiff ℝ ∞ B) (pB : CoverPeriodic B) (t : ℝ) :
    physicalMean (B ∘ fun x => η (t,x))=physicalMean B := by
  funext j
  exact smooth_flow_scalar_mean flow sy py div (fun x => B x j) ((contDiff_apply ℝ ℝ j).comp sB)
    (fun x y h => congrFun (pB x y h) j) t

#print axioms integral_transport_zero
#print axioms smooth_flow_respects_lifts
#print axioms smooth_flow_scalar_mean
#print axioms actual_flow_preserves_physicalMean
end QSR.MagneticWiener
