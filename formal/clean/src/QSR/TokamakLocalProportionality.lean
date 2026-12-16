import QSR.DenseRank
import QSR.TokamakSmoothTube

/-! A fixed commuting Euclidean rotation around the whole critical axis is
a single nonzero constant multiple of the original smooth QS generator on
one uniform closed tube in the original domain. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.VacuumRank QSR.FluxTransport QSR.Rescale QSR.Rotation QSR.RotationVariation
open Matrix Set Filter Metric
open scoped Topology ContDiff
open private generator_nonzero_inside from QSR.DenseRank

/-- Local proportionality on any connected open full-rank subset. Equilibrium
and strong quasisymmetry are those of the original full domain. -/
theorem tokamak_proportional_on_full_rank_open {Ω U : Set V} {B u X : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (op : IsOpen U) (conn : IsPreconnected U) (sub : U ⊆ Ω) (rank : ∀ x∈U, delta B x≠0)
    (sx : SmoothNear (closure Ω) X) (kill : Killing Ω X)
    (comm : ∀ x∈U, fderiv ℝ B x (X x) = fderiv ℝ X x (B x)) (nonzero : ∃ z∈U,X z≠0) :
    ∃ c : ℝ, c≠0 ∧ ∀ x∈U, X x=c • u x := by
  let f := fun y => (X y ⬝ᵥ B y)/(u y ⬝ᵥ B y)
  have observations (x : V) (hx : x∈U) := killing_observations_on_open op sub he sx kill comm hx
  have regular (x : V) (hx : x∈U) : u x ⬝ᵥ B x ≠ 0 ∧ X x = f x • u x := by
    have normal (v : V) (d1 : fderiv ℝ (strength B) x v=0) (d2 : fderiv ℝ (alongB B) x v=0) :
        delta B x • v = (v ⬝ᵥ B x) • numerator B x :=
      common_normal ((eval_grad _ _ _).trans d1) ((eval_grad _ _ _).trans d2)
    obtain ⟨uh,ug,_⟩ := generator_invariants ho he hq (sub hx)
    obtain ⟨xh,xg,_⟩ := observations x hx
    have un := normal (u x) uh ug
    have xn := normal (X x) xh xg
    have nz : u x ⬝ᵥ B x ≠ 0 := by
      intro h
      exact smul_ne_zero (rank x hx) (generator_nonzero_inside ho he hq (sub hx)) (by simpa [h] using un)
    refine ⟨nz,(smul_right_injective _ (rank x hx)) ?_⟩
    change delta B x • X x = delta B x • (f x • u x)
    rw [smul_comm _ (f x),un,xn,smul_smul]
    simp [f,nz]
  have su (x : V) (hx : x∈U) := smoothAt_of_near hq.smoothU (subset_closure (sub hx))
  have sb (x : V) (hx : x∈U) := smoothAt_of_near he.smoothB (subset_closure (sub hx))
  have sx' (x : V) (hx : x∈U) := smoothAt_of_near sx (subset_closure (sub hx))
  have ub (x : V) (hx : x∈U) : ContDiffAt ℝ ∞ (fun y => u y ⬝ᵥB y) x :=
    (dotCLM.contDiff.contDiffAt.comp x (su x hx)).clm_apply (sb x hx)
  have sf (x : V) (hx : x∈U) : ContDiffAt ℝ ∞ f x :=
    (((dotCLM.contDiff.contDiffAt.comp x (sx' x hx)).clm_apply (sb x hx)).div (ub x hx) (regular x hx).1)
  have scaled (x : V) (hx : x∈U) : QSR.Rescale.residual B (fun y => f y • u y) x = 0 := by
    have near : (fun y => (f y • u y) ⬝ᵥ B y) =ᶠ[𝓝 x] fun y => X y ⬝ᵥ B y := by
      filter_upwards [op.mem_nhds hx] with y hy
      rw [(regular y hy).2]
    have gradEq : grad (fun y => (f y • u y) ⬝ᵥ B y) x = grad (fun y => X y ⬝ᵥ B y) x :=
      funext fun i => congrArg (fun A : V →L[ℝ] ℝ => A (basisVec i)) near.fderiv_eq
    change curl (fieldJet B x) ×₃ (f x • u x) + _ = 0
    rw [gradEq,← (regular x hx).2]
    exact (observations x hx).2.2
  have ratio := factor_constant_of_dense U B u f op conn
    (fun x hx => ((sf x hx).of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))).contDiffWithinAt)
    (fun x hx => ((ub x hx).differentiableAt (by simp)).differentiableWithinAt)
    (fun x hx => subset_closure (show x∈{y∈U | u y ⬝ᵥ B y ≠ 0} from ⟨hx,(regular x hx).1⟩))
    (fun x hx => hq.covectorEq x (sub hx)) scaled
  obtain ⟨z,hz,nz⟩ := nonzero
  refine ⟨f z,fun h => nz (by simpa [h] using (regular z hz).2),fun x hx => ?_⟩
  rw [(regular x hx).2,ratio x hx z hz]

/-- All critical-axis germs use one connected open component and hence one
constant. A compactness margin puts the *closed* Euclidean tube inside it. -/
theorem tokamak_axis_rotation_proportional_of_germs {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o : V} (ha : a≠0)
    (germs : ∀ x∈closure Ω, grad ψ x = 0 → variation (K a o) B =ᶠ[𝓝 x] 0) :
    ∃ (c ε : ℝ), c≠0 ∧ 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y∈Ω ∧ K a o y=c • u y := by
  obtain ⟨γ,param,inside,crit,_⟩ := hq.flux.axis
  let O := Ω ∩ (interior {y : V | variation (K a o) B y=0} ∩ interior {y : V | delta B y≠0})
  have oo : IsOpen O := ho.isOpen.inter (isOpen_interior.inter isOpen_interior)
  have covered : range γ ⊆ O := by
    intro x hx
    have ix := inside hx
    have cl := subset_closure ix
    have critical := (crit x cl).mpr hx
    have rk := strongQS_axis_rank ho he hq cl critical
    have dr := (data_smooth (smoothAt_of_near he.smoothB cl)).2.2.2.2.continuousAt
    exact ⟨ix,mem_interior_iff_mem_nhds.mpr (germs x cl critical),mem_interior_iff_mem_nhds.mpr (dr.eventually_ne rk)⟩
  let U := connectedComponentIn O (γ 0)
  have uopen : IsOpen U := oo.connectedComponentIn
  have uin : U ⊆ O := connectedComponentIn_subset O (γ 0)
  have allaxis : range γ ⊆ U := (isPreconnected_range param.1.continuous).subset_connectedComponentIn (mem_range_self 0) covered
  have dx (y : V) : fderiv ℝ (K a o) y=crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  have smoothK : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have kill : Killing Ω (K a o) := by
    intro x _; ext i j
    fin_cases i <;> fin_cases j <;> simp [strain,fieldJet,dx,crossCLM,cross_apply,basisVec]
  obtain ⟨t,nz⟩ := exists_nonfixed_on_axis (o:=o) param ha
  have comm (y : V) (hy : y∈U) : fderiv ℝ B y (K a o y) = fderiv ℝ (K a o) y (B y) :=
    sub_eq_zero.mp (show variation (K a o) B y=0 from interior_subset (s:={z : V | variation (K a o) B z=0}) (uin hy).2.1)
  obtain ⟨c,cn,proportional⟩ := tokamak_proportional_on_full_rank_open ho he hq uopen
    isPreconnected_connectedComponentIn (fun _ hx => (uin hx).1)
    (fun _ hx => interior_subset (s:={z : V | delta B z≠0}) (uin hx).2.2) ⟨univ,isOpen_univ,subset_univ _,smoothK.contDiffOn⟩ kill comm
    ⟨γ t,allaxis (mem_range_self t),nz⟩
  obtain ⟨d,dp,sub⟩ := (compact_axis_range param).exists_thickening_subset_open uopen allaxis
  refine ⟨c,d/2,cn,half_pos dp,?_⟩
  intro x hx hcx y sq
  have near : dist y x < d := by
    apply (dist_pi_lt_iff dp).mpr
    intro i
    have comp := Finset.single_le_sum (f:=fun j : Fin 3 => (y j-x j)*(y j-x j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    change (y i-x i)*(y i-x i) ≤ (y-x) ⬝ᵥ (y-x) at comp
    rw [Real.dist_eq,abs_lt]; constructor <;> nlinarith [sq,comp,sq_nonneg (d/2)]
  have inU := sub (mem_thickening_iff.mpr ⟨x,(crit x hx).mp hcx,near⟩)
  exact ⟨(uin inU).1,proportional y inU⟩

/-- Direct consumption of the full tube conclusion of `tokamak_uniform_euclidean_tube`. -/
theorem tokamak_axis_rotation_proportional_of_tube {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o : V} (ha : a≠0)
    (tube : ∃ ε : ℝ, 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y∈Ω ∧ variation (K a o) B y=0) :
    ∃ (c ε : ℝ), c≠0 ∧ 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x) ≤ ε^2 → y∈Ω ∧ K a o y=c • u y := by
  obtain ⟨ε,pos,all⟩ := tube
  apply tokamak_axis_rotation_proportional_of_germs ho he hq ha
  intro x hx hcx
  have dis : Continuous (fun y : V => (y-x) ⬝ᵥ (y-x)) :=
    (dotCLM.continuous.comp (continuous_id.sub continuous_const)).clm_apply (continuous_id.sub continuous_const)
  have small : ∀ᶠ y in 𝓝 x, (y-x) ⬝ᵥ (y-x)<ε^2 := dis.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  exact small.mono (fun y hy => (all x hx hcx y hy.le).2)

#print axioms killing_observations_on_open
#print axioms tokamak_proportional_on_full_rank_open
#print axioms tokamak_axis_rotation_proportional_of_germs
#print axioms tokamak_axis_rotation_proportional_of_tube
end QSR.Target
