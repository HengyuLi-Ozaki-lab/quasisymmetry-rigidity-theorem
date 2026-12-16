import QSR.TokamakSecondOrderSystem
import QSR.TokamakOperatorBound

/-! The common fourth-order differential inequality for the actual corrected
rotation fields, on a single neighborhood of each magnetic axis point. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.FluxTransport QSR.RotationVariation
open QSR.TokamakScalarCommutator QSR.TokamakOperatorBound Matrix Filter Set Finset
open scoped Topology ContDiff

/-- Pure second order part of the outer operator, with its actual coefficients. -/
def tokamakPrincipalAction (L : Coefficients) (f : Scalar) (x : V) : ℝ :=
  ∑ j, ∑ k, L (.second j k) x * derivative (.second j k) f x

private theorem partial_eqOn {O : Set V} (op : IsOpen O) {f g : Scalar} (h : EqOn f g O) (j : Fin 3) :
    EqOn (cartesianPartial j f) (cartesianPartial j g) O := fun _ hy =>
  DFunLike.congr_fun ((h.eventuallyEq_of_mem (op.mem_nhds hy)).fderiv_eq (𝕜 := ℝ)) _

private theorem op_eqOn {O : Set V} (op : IsOpen O) {f g : Scalar} (h : EqOn f g O) (a : Coefficients) :
    EqOn (scalarOperator a f) (scalarOperator a g) O := by
  intro y hy
  unfold scalarOperator
  apply sum_congr rfl
  intro t _
  apply congrArg (a t y * ·)
  cases t with
  | value => exact h hy
  | first j => exact partial_eqOn op h j hy
  | second j k => exact partial_eqOn op (partial_eqOn op h k) j hy

private def componentTrace (i : Fin 3) : Expression 3 :=
  fun u y => ∑ j, cartesianPartial j (cartesianPartial j (u i)) y

private theorem componentTrace_correct {O : Set V} (op : IsOpen O) {U : Field}
    (hU : ∀ y ∈ O, ContDiffAt ℝ ∞ U y) (i : Fin 3) :
    EqOn (fun y => tokamakLaplacian U y i) (componentTrace i (fun k y => U y k)) O := by
  intro y hy
  simp only [tokamakLaplacian, Finset.sum_apply, componentTrace]
  apply sum_congr rfl
  intro j _
  let v := basisVec j
  let H : (V →L[ℝ] V) →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ V v)
  have one : EqOn (cartesianPartial j fun z => U z i) (fun z => H (fderiv ℝ U z)) O := by
    intro z hz
    exact DFunLike.congr_fun (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp z
      ((hU z hz).differentiableAt (by simp)).hasFDerivAt).fderiv) _
  have d := (H.hasFDerivAt.comp y (((hU y hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [partial_eqOn op one j hy]
  exact (DFunLike.congr_fun d v).symm

private def traceDrift (L : Coefficients) (i : Fin 3) : Expression 3 := fun u y =>
  ∑ j, L (.first j) y * cartesianPartial j (componentTrace i u) y

private theorem traceDrift_form {O : Set V} (op : IsOpen O) (L : Coefficients)
    (hl : ∀ t, ContDiffOn ℝ ∞ (L t) O) (i : Fin 3) : Form O 3 (traceDrift L i) := by
  have lap : Form O 2 (componentTrace i) := Form.finSum _ _ fun j _ =>
    Form.atom (n := 2) i (.inr (j,.inr (j,())))
  exact Form.finSum _ _ fun j _ => Form.scale _ (hl (.first j)) (lap.differentiate op j)

/-- Both left sides use the actual vector Laplacian. The single constant also
bounds the pure second-order factor acting on this Laplacian. -/
def TokamakFourthOrderBounds (B : Field) (p α : Scalar) (y : V) (C : ℝ) : Prop :=
  ∀ a o : V, ∀ i : Fin 3,
    let U := corrected (K a o) B p
    let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
    let f := fun z => tokamakLaplacian U z i
    let J := jetMass 3 (fun k z => U z k) y
    |scalarOperator L f y| ≤ C * J ∧ |tokamakPrincipalAction L f y| ≤ C * J

private theorem actual_bounds_on_patch {Ω O : Set V} {B : Field} {p α η : Scalar}
    {E : V → TokamakFirstJet →L[ℝ] V} (he : Equilibrium Ω B p) (sub : O ⊆ Ω)
    (patch : TokamakSecondOrderPatch O B p α η E) (x : V) (hx : x ∈ O) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, y ∈ O ∧ TokamakFourthOrderBounds B p α y C := by
  let L := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
  let Q := fun i => tokamakOperatorCoefficients B 0 (tokamakInnerCovector B p α η i)
  let b := fun (k : Fin 3) (z : V) => 2 * B z k
  let N := cartesianFirstCoefficients (tokamakPairedLower B E)
  let projE := fun (i : Fin 3) (z : V) => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp (E z)
  let M := fun i => cartesianFirstCoefficients (projE i)
  have sb (k : Fin 3) : ContDiffOn ℝ ∞ (b k) O := fun _ hy =>
    (contDiffAt_const.mul (contDiffAt_pi.mp (smoothAt_of_near he.smoothB (subset_closure (sub hy))) k)).contDiffWithinAt
  have sm (i : Fin 3) : (M i).smooth O :=
    cartesianFirstCoefficients_smooth _ (contDiffOn_const.clm_comp patch.lowerSmooth)
  obtain ⟨C, cp, hc⟩ := common_fourth_order_bound_of_equations patch.openSet L Q b N M patch.outerSmooth
    patch.innerSmooth sb (cartesianFirstCoefficients_smooth _ patch.pairedSmooth) sm x hx
  obtain ⟨D, dp, hd⟩ := family_local_bound patch.openSet _ (traceDrift_form patch.openSet L patch.outerSmooth) x hx
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [hc,hd] with y cy dy
  refine ⟨cy.1, ?_⟩
  intro a o i
  let U := corrected (K a o) B p
  let u : Input 3 := fun k z => U z k
  let s := scalarVariation (K a o) B p
  let f := fun (k : Fin 3) (z : V) => tokamakLaplacian U z k
  have su (z : V) (hz : z ∈ O) : ContDiffAt ℝ ∞ U z := (tokamak_corrected_regular he (subset_closure (sub hz)) a o).1
  have hu : SmoothInput O u := fun k _ hz => (contDiffAt_pi.mp (su _ hz) k).contDiffWithinAt
  have pair : EqOn s (valueObservation b u) O := by
    intro z hz
    have h := scalar_eq_dot he (sub hz) a o
    change scalarVariation (K a o) B p z = _
    rw [h]
    simp only [valueObservation,b,u,U,dotProduct,Finset.mul_sum, mul_assoc]
  have veq (k : Fin 3) : EqOn (f k) (fun z => scalarOperator (Q k) (valueObservation b u) z + (M k).apply u z) O := by
    intro z hz
    have eq := (patch.equations z hz a o).2 k
    change f k z = scalarOperator (Q k) (valueObservation b u) z + (cartesianFirstCoefficients (projE k)).apply (fun j w => U w j) z
    rw [← op_eqOn patch.openSet pair (Q k) hz, cartesian_first_coefficients_apply _ U z ((su z hz).differentiableAt (by simp))]
    exact eq
  have seqn : EqOn (scalarOperator L (valueObservation b u)) (N.apply u) O := by
    intro z hz
    rw [← op_eqOn patch.openSet pair L hz, cartesian_first_coefficients_apply _ U z ((su z hz).differentiableAt (by simp))]
    exact (patch.equations z hz a o).1
  have full := cy.2 u f hu veq seqn i
  have drift := dy.2 i u hu
  have nJ : 0 ≤ jetMass 3 u y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  change |scalarOperator L (f i) y| ≤ (C+D) * jetMass 3 u y ∧ |tokamakPrincipalAction L (f i) y| ≤ (C+D)*jetMass 3 u y
  constructor
  · exact full.trans (mul_le_mul_of_nonneg_right (by linarith) nJ)
  · have hf := componentTrace_correct patch.openSet su i
    have split : scalarOperator L (f i) y = traceDrift L i u y + tokamakPrincipalAction L (f i) y := by
      unfold scalarOperator traceDrift tokamakPrincipalAction
      rw [tokamak_sum_cartesian_terms]
      change 0 * _ + _ + _ = _
      rw [zero_mul,zero_add]
      congr 1
      apply sum_congr rfl
      intro j _
      exact congrArg (L (.first j) y * ·) (partial_eqOn patch.openSet hf j cy.1)
    have diff : tokamakPrincipalAction L (f i) y = scalarOperator L (f i) y - traceDrift L i u y := by linarith
    rw [diff,add_mul]
    exact (abs_sub _ _).trans (add_le_add full drift)

/-- For every magnetic axis point the equilibrium and strong-QS data alone
supply one elliptic neighborhood and one constant for every rotation. -/
theorem strongQS_axis_fourth_order_inequality {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ α : Scalar, ∀ x ∈ closure Ω, grad ψ x = 0 → α x = 0 ∧
      ∃ (W : Set V) (C : ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧ 0 < C ∧
        ContDiffOn ℝ ∞ α W ∧
        (∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) W) ∧
        ∀ y ∈ W, TokamakFourthOrderBounds B p α y C ∧
          ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ tokamakEllipticSymbol B p α y ξ ∧
            tokamakEllipticSymbol B p α y ξ ≤ 3*(ξ ⬝ᵥ ξ)/2 := by
  obtain ⟨α,η,E,axis⟩ := strongQS_axis_second_order_patch ho he hq
  refine ⟨α, ?_⟩
  intro x hx hcrit
  obtain ⟨zero,O,inside,sub,patch,ell⟩ := axis x hx hcrit
  obtain ⟨C,cp,near⟩ := actual_bounds_on_patch he sub patch x inside
  obtain ⟨W,small,wop,win⟩ := mem_nhds_iff.mp near
  have within : W ⊆ O := fun _ hy => (small hy).1
  exact ⟨zero,W,C,wop,win,within.trans sub,cp,patch.alphaSmooth.mono within,fun t => (patch.outerSmooth t).mono within,
    fun y hy => ⟨(small hy).2,ell y (within hy)⟩⟩

#print axioms strongQS_axis_fourth_order_inequality
end QSR.Target
