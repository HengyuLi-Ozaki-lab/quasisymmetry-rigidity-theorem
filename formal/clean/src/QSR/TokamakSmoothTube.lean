import QSR.TokamakSmoothProfiles
import QSR.AxisCircle
import Mathlib.Topology.MetricSpace.Thickening

/-! Local recovery after strong unique continuation and a uniform physical tube.
Squared distance in the last conclusion is the Euclidean dot product. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.FluxTransport QSR.Rotation QSR.RotationVariation Matrix Filter Set Metric
open scoped Topology ContDiff

/-- The pressure elimination identity recovers the ordinary rotational commutator
from a zero germ of the corrected field whenever the profile denominator is nonzero. -/
theorem tokamak_recover_rotation_germ {Ω : Set V} {B : Field} {p : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) {a o x : V} (hx : x ∈ Ω)
    (coeff : ∀ᶠ y in 𝓝 x, ∃ ph pg : ℝ,
      fderiv ℝ p y = ph • fderiv ℝ (strength B) y + pg • fderiv ℝ (alongB B) y ∧
      denominator ph pg (alongB B y) (strength B y) ≠ 0)
    (zeroU : corrected (K a o) B p =ᶠ[𝓝 x] 0) :
    variation (K a o) B =ᶠ[𝓝 x] 0 := by
  have zeroS : scalarVariation (K a o) B p =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [ho.isOpen.mem_nhds hx,zeroU] with y hy hz
    rw [scalar_eq_dot he hy,show corrected (K a o) B p y = 0 from hz,dotProduct_zero,mul_zero]
  filter_upwards [ho.isOpen.mem_nhds hx,coeff,zeroU,eventually_eventually_nhds.mpr zeroS]
    with y hy ⟨ph,pg,hprofile,den⟩ hu hs
  have hBs : act B (scalarVariation (K a o) B p) y = 0 := by
    have hsG : scalarVariation (K a o) B p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hs
    rw [act,hsG.fderiv_eq,fderiv_const]
    rfl
  have U0 : corrected (K a o) B p y = 0 := hu
  have elim := (pressure_elimination ho he hy a o ph pg hprofile).2
  rw [hs.self_of_nhds,hBs] at elim
  simp only [act,U0,map_zero,mul_zero,zero_add,add_zero] at elim
  have yp : act (K a o) p y = 0 := (mul_eq_zero.mp elim).resolve_left den
  simpa only [corrected,yp,zero_div,zero_smul,add_zero] using U0

/-- Pointwise zero germs on the actual critical axis give one positive Euclidean
radius. The entire closed tube is inside the original open domain. -/
theorem tokamak_uniform_euclidean_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (hq : StrongQS Ω B p ψ u) {a o : V}
    (germs : ∀ x ∈ closure Ω, grad ψ x = 0 → variation (K a o) B =ᶠ[𝓝 x] 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y ∈ Ω ∧ variation (K a o) B y = 0 := by
  obtain ⟨γ,hγ,inside,crit,_⟩ := hq.flux.axis
  let U := Ω ∩ interior {y : V | variation (K a o) B y = 0}
  have op : IsOpen U := ho.isOpen.inter isOpen_interior
  have contains : range γ ⊆ U := by
    intro x hx
    have hΩ := inside hx
    exact ⟨hΩ,mem_interior_iff_mem_nhds.mpr
      (germs x (subset_closure hΩ) ((crit x (subset_closure hΩ)).mpr hx))⟩
  obtain ⟨d,hd,sub⟩ := (compact_axis_range hγ).exists_thickening_subset_open op contains
  refine ⟨d/2,half_pos hd,?_⟩
  intro x hx hc y sq
  have near : dist y x < d := by
    apply (dist_pi_lt_iff hd).mpr
    intro i
    have comp := Finset.single_le_sum (f := fun k : Fin 3 => (y k-x k)*(y k-x k))
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    change (y i-x i)*(y i-x i) ≤ (y-x) ⬝ᵥ (y-x) at comp
    rw [Real.dist_eq,abs_lt]
    constructor <;> nlinarith [sq,comp,sq_nonneg (d/2)]
  have mem := sub (mem_thickening_iff.mpr ⟨x,(crit x hx).mp hc,near⟩)
  exact ⟨mem.1,(interior_subset (s := {z : V | variation (K a o) B z = 0}) mem.2)⟩

/-- After pointwise strong unique continuation for the actual corrected field,
no chart, profile or uniformity hypotheses are needed to recover a physical tube. -/
theorem strongQS_tube_of_corrected_zero_germs {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o : V}
    (localU : ∀ x ∈ closure Ω, grad ψ x = 0 → corrected (K a o) B p =ᶠ[𝓝 x] 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y ∈ Ω ∧ variation (K a o) B y = 0 := by
  obtain ⟨H,r,P,L,_,_,_,profiles,axis⟩ := strongQS_axis_smooth_profiles ho he hq
  apply tokamak_uniform_euclidean_tube ho hq
  intro x hx crit
  obtain ⟨_,germ⟩ := axis x hx crit
  apply tokamak_recover_rotation_germ ho he (germ.self_of_nhds.1) _ (localU x hx crit)
  let N := tokamakMagneticObservations B H
  have same : p =ᶠ[𝓝 x] P ∘ N := germ.mono fun _ h => h.2.2.1
  filter_upwards [germ,eventually_eventually_nhds.mpr same] with y hy eqn
  obtain ⟨sp,_,pos⟩ := profiles _ hy.2.1
  refine ⟨fderiv ℝ P (N y) (1,0),fderiv ℝ P (N y) (0,1),
    tokamak_profile_differential he (subset_closure hy.1) (sp.differentiableAt (by simp)) eqn,?_⟩
  exact (show 0 < denominator (fderiv ℝ P (N y) (1,0)) (fderiv ℝ P (N y) (0,1))
    (alongB B y) (strength B y) by
    simpa only [tokamakProfileDenominator,tokamakMagneticObservations,N,add_sub_cancel] using pos).ne'

#print axioms strongQS_tube_of_corrected_zero_germs
#print axioms tokamak_recover_rotation_germ
#print axioms tokamak_uniform_euclidean_tube
end QSR.Target
