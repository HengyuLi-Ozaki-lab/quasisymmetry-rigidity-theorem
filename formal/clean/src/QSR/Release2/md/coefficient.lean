import QSR.TokamakLocalProportionality
import QSR.Release2.mb.level_connectivity

/-! The original magnetic covector equation rules out a spatially varying
factor between a commuting rotation and the given generator wherever their
pairing with the magnetic field is nonzero. -/
noncomputable section
set_option autoImplicit false
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.Rescale Matrix Set Filter
open scoped ContDiff Topology

def rotationCoefficient (a o : V) (B u : Field) (x : V) : ℝ :=
  (K a o x ⬝ᵥ B x)/(u x ⬝ᵥ B x)

private theorem rotation_smooth (a o : V) : ContDiff ℝ ∞ (K a o) :=
  (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)

private theorem rotation_kills (a o : V) (Ω : Set V) : Killing Ω (K a o) := by
  have dx (x : V) : fderiv ℝ (K a o) x=crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  intro y _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [strain,fieldJet,dx,crossCLM,cross_apply,basisVec]

theorem rotation_coefficient_value {a o : V} {B u : Field} {z : V}
    (nz : B z ⬝ᵥ u z≠0) (parallel : ∃ k : ℝ, K a o z=k • u z) :
    K a o z=rotationCoefficient a o B u z • u z := by
  obtain ⟨k,hk⟩ := parallel
  have nz' : u z ⬝ᵥ B z≠0 := by rwa [dotProduct_comm]
  simp [rotationCoefficient,hk,smul_dotProduct,nz']

/-- A smooth local proportionality coefficient has zero differential. The
open-set symmetry and Q3 refer to the original magnetic fields. -/
theorem rotation_coefficient_fderiv {Ω U : Set V} {B u : Field} {p ψ : Scalar} (a o : V)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (op : IsOpen U) (sub : U⊆Ω)
    (comm : ∀ y∈U, variation (K a o) B y=0)
    (parallel : ∀ y∈U, ∃ k : ℝ, K a o y=k • u y)
    (pair : ∀ y∈U, B y ⬝ᵥ u y≠0) {x : V} (inside : x∈U) :
    ContDiffAt ℝ ∞ (rotationCoefficient a o B u) x ∧ fderiv ℝ (rotationCoefficient a o B u) x=0 := by
  let f := rotationCoefficient a o B u
  have sk := rotation_smooth a o
  have su := smoothAt_of_near hq.smoothU (subset_closure (sub inside))
  have sb := smoothAt_of_near he.smoothB (subset_closure (sub inside))
  have raw : ContDiffAt ℝ ∞ (fun y => u y ⬝ᵥ B y) x :=
    (dotCLM.contDiff.contDiffAt.comp x su).clm_apply sb
  have nz : u x ⬝ᵥ B x≠0 := by rw [dotProduct_comm]; exact pair _ inside
  have sf : ContDiffAt ℝ ∞ f x :=
    ((dotCLM.contDiff.contDiffAt.comp x sk.contDiffAt).clm_apply sb).div raw nz
  have val (y : V) (hy : y∈U) : K a o y=f y • u y := rotation_coefficient_value (pair y hy) (parallel y hy)
  have eqn : (fun y => (f y • u y) ⬝ᵥ B y) =ᶠ[𝓝 x] fun y => K a o y ⬝ᵥ B y := by
    filter_upwards [op.mem_nhds inside] with y hy
    rw [val y hy]
  have cov := (killing_observations_on_open op sub he ⟨univ,isOpen_univ,subset_univ _,sk.contDiffOn⟩
    (rotation_kills a o Ω) (fun y hy => sub_eq_zero.mp (comm y hy)) inside).2.2
  have scaled : residual B (fun y => f y • u y) x=0 := by
    have dg : grad (fun y => (f y • u y) ⬝ᵥ B y) x=grad (fun y => K a o y ⬝ᵥ B y) x :=
      funext fun i => congrArg (fun A : V →L[ℝ] ℝ => A (basisVec i)) eqn.fderiv_eq
    change curl (fieldJet B x) ×₃ (f x • u x)+_=0
    rw [dg,←val x inside]
    exact cov
  have e := residual_smul B u f x (sf.differentiableAt (by simp)) (raw.differentiableAt (by simp))
  have basisEq : residual B u x=0 := hq.covectorEq _ (sub inside)
  rw [scaled,basisEq,smul_zero,zero_add] at e
  have zero := (smul_eq_zero.mp e.symm).resolve_left nz
  refine ⟨sf,ContinuousLinearMap.ext fun v => ?_⟩
  rw [←eval_grad,zero,dotProduct_zero]
  rfl

/-- On the complete regular region of the physical domain the single ratio
is constant; the geometric rotation is nonzero there at some point. -/
theorem regular_rotation_constant {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) {a o : V} (an : a≠0)
    (comm : ∀ y∈Ω, grad ψ y≠0 → variation (K a o) B y=0)
    (parallel : ∀ y∈Ω, grad ψ y≠0 → ∃ k : ℝ, K a o y=k • u y)
    (pair : ∀ y∈Ω, grad ψ y≠0 → B y ⬝ᵥ u y≠0) :
    ∃ c : ℝ, c≠0 ∧ ∀ y∈Ω, grad ψ y≠0 → K a o y=c • u y := by
  classical
  let D := {x∈Ω | grad ψ x≠0}
  have connected := strongQS_regular_region_connected ho he hq
  obtain ⟨γ,pa,_,crit,_⟩ := hq.flux.axis
  have shape : D=Ω \ range γ := by
    ext x
    exact ⟨fun h => ⟨h.1,fun ax => h.2 ((crit x (subset_closure h.1)).mpr ax)⟩,
      fun h => ⟨h.1,fun cr => h.2 ((crit x (subset_closure h.1)).mp cr)⟩⟩
  have op : IsOpen D := shape ▸ ho.isOpen.sdiff (compact_axis_range pa).isClosed
  have data (y : V) (hy : y∈D) := rotation_coefficient_fderiv a o he hq op
    (fun _ h => h.1) (fun z h => comm z h.1 h.2) (fun z h => parallel z h.1 h.2)
    (fun z h => pair z h.1 h.2) hy
  obtain ⟨c,same⟩ := op.exists_is_const_of_fderiv_eq_zero connected.isPreconnected
    (fun y hy => ((data y hy).1.differentiableAt (by simp)).differentiableWithinAt) (fun y hy => (data y hy).2)
  have prop (y : V) (hy : y∈D) : K a o y=c • u y := by
    rw [←same y hy]
    exact rotation_coefficient_value (pair y hy.1 hy.2) (parallel y hy.1 hy.2)
  refine ⟨c,?_,fun y hy r => prop y ⟨hy,r⟩⟩
  intro cn
  obtain ⟨z,hz⟩ := connected.nonempty
  have zero : K a o =ᶠ[𝓝 z] 0 := by
    filter_upwards [op.mem_nhds hz] with y hy
    simpa [cn] using prop y hy
  have dx : fderiv ℝ (K a o) z=crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const o)).fderiv
  have e : crossCLM a=0 := by simpa [dx] using zero.fderiv_eq (𝕜:=ℝ)
  have each (i : Fin 3) : a ×₃ basisVec i=0 := DFunLike.congr_fun e (basisVec i)
  have e₀ := congrFun (each 1) 2
  have e₁ := congrFun (each 0) 2
  have e₂ := congrFun (each 0) 1
  simp [basisVec,cross_apply,Pi.single_apply] at e₀ e₁ e₂
  exact an (funext fun i => by fin_cases i <;> assumption)

#print axioms rotation_coefficient_value
#print axioms rotation_coefficient_fderiv
#print axioms regular_rotation_constant
end QSR.Target
