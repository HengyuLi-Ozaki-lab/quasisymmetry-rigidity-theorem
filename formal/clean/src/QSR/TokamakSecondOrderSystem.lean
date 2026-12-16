import QSR.TokamakPhysicalOperators
import QSR.TokamakPhysicalLaplacian
import QSR.TokamakSmoothSymbol

/-! The paired scalar and vector equations with physical, smooth coefficients,
on one open neighborhood of a given axis point and for all rotations there. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.FluxTransport QSR.RotationVariation QSR.TokamakScalarCommutator
open Matrix Filter Set
open scoped Topology ContDiff

def tokamakOuterCovector (B : Field) (p α : Scalar) (x : V) : V →L[ℝ] ℝ :=
  (2*α x/strength B x) • dotCLM (grad (totalPressure p B) x)

def tokamakInnerCovector (B : Field) (p α η : Scalar) (i : Fin 3) (x : V) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (tokamakSystemScalar B α x • ContinuousLinearMap.id ℝ V + crossCLM (tokamakSystemVector B p α η x))

def tokamakPairedLower (B : Field) (E : V → TokamakFirstJet →L[ℝ] V) (x : V) :
    TokamakFirstJet →L[ℝ] ℝ :=
  (2:ℝ) • ((dotCLM (B x)).comp (E x) +
      (dotCLM (tokamakLaplacian B x)).comp (ContinuousLinearMap.fst ℝ V (V →L[ℝ] V))) +
    (4:ℝ) • ∑ i : Fin 3, (dotCLM (fderiv ℝ B x (basisVec i))).comp
      ((ContinuousLinearMap.apply ℝ V (basisVec i)).comp (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V)))

private theorem paired_smooth {B : Field} {E : V → TokamakFirstJet →L[ℝ] V} {x : V}
    (hb : ContDiffAt ℝ ∞ B x) (he : ContDiffAt ℝ ∞ E x) :
    ContDiffAt ℝ ∞ (tokamakPairedLower B E) x := by
  have db := hb.fderiv_right (m := ∞) (by simp)
  have lap : ContDiffAt ℝ ∞ (tokamakLaplacian B) x :=
    ContDiffAt.sum fun _ _ => (((db.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  exact (contDiffAt_const.smul (((dotCLM.contDiff.contDiffAt.comp x hb).clm_comp he).add
    ((dotCLM.contDiff.contDiffAt.comp x lap).clm_comp contDiffAt_const))).add
    (contDiffAt_const.smul (ContDiffAt.sum fun _ _ =>
      (dotCLM.contDiff.contDiffAt.comp x (db.clm_apply contDiffAt_const)).clm_comp contDiffAt_const))

private theorem covector_smooth {Ω : Set V} {B : Field} {p α η : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x∈Ω) (sa : ContDiffAt ℝ ∞ α x) (se : ContDiffAt ℝ ∞ η x) :
    ContDiffAt ℝ ∞ (tokamakOuterCovector B p α) x ∧
      ∀ i, ContDiffAt ℝ ∞ (tokamakInnerCovector B p α η i) x := by
  have sb := smoothAt_of_near he.smoothB (subset_closure hx)
  have sp := smoothAt_of_near he.smoothP (subset_closure hx)
  have sh : ContDiffAt ℝ ∞ (strength B) x := (dotCLM.contDiff.contDiffAt.comp x sb).clm_apply sb
  have st : ContDiffAt ℝ ∞ (totalPressure p B) x := (contDiffAt_const.mul sp).add sh
  have gr : ContDiffAt ℝ ∞ (grad (totalPressure p B)) x :=
    coordGradient.contDiff.contDiffAt.comp x (st.fderiv_right (m := ∞) (by simp))
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero _ (subset_closure hx))
  have sg : ContDiffAt ℝ ∞ (alongB B) x := (sh.fderiv_right (m := ∞) (by simp)).clm_apply sb
  have sc : ContDiffAt ℝ ∞ (tokamakSystemScalar B α) x :=
    (((sa.mul sg).div (sh.pow 2) (pow_ne_zero _ hn)).neg)
  have sv : ContDiffAt ℝ ∞ (tokamakSystemVector B p α η) x := (se.smul sb).add
    ((sa.div (sh.pow 2) (pow_ne_zero _ hn)).smul ((crossCLM.contDiff.contDiffAt.comp x sb).clm_apply gr))
  exact ⟨((contDiffAt_const.mul sa).div sh hn).smul (dotCLM.contDiff.contDiffAt.comp x gr),
    fun _ => contDiffAt_const.clm_comp ((sc.smul contDiffAt_const).add (crossCLM.contDiff.contDiffAt.comp x sv))⟩

/-- On an actual open neighborhood the same coefficient arrays give Ls=N₁U and
ΔU_i=Q_i s+M₁U_i. Both lower terms are smooth linear functions of (U,DU). -/
structure TokamakSecondOrderPatch (O : Set V) (B : Field) (p α η : Scalar)
    (E : V → TokamakFirstJet →L[ℝ] V) : Prop where
  openSet : IsOpen O
  outerSmooth : ∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) O
  innerSmooth : ∀ i t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 0 (tokamakInnerCovector B p α η i) t) O
  lowerSmooth : ContDiffOn ℝ ∞ E O
  pairedSmooth : ContDiffOn ℝ ∞ (tokamakPairedLower B E) O
  alphaSmooth : ContDiffOn ℝ ∞ α O
  equations : ∀ x ∈ O, ∀ a o : V,
    let U := corrected (K a o) B p
    let s := scalarVariation (K a o) B p
    let j := (U x,fderiv ℝ U x)
    scalarOperator (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) s x =
      tokamakPairedLower B E x j ∧
    ∀ i, tokamakLaplacian U x i = scalarOperator
      (tokamakOperatorCoefficients B 0 (tokamakInnerCovector B p α η i)) s x + E x j i

theorem strongQS_axis_second_order_patch {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (α η : Scalar) (E : V → TokamakFirstJet →L[ℝ] V), ∀ x ∈ closure Ω, grad ψ x = 0 →
      α x = 0 ∧ ∃ O : Set V, x ∈ O ∧ O ⊆ Ω ∧ TokamakSecondOrderPatch O B p α η E ∧
        ∀ y ∈ O, ∀ ξ : V, (ξ ⬝ᵥ ξ)/2 ≤ tokamakEllipticSymbol B p α y ξ ∧
          tokamakEllipticSymbol B p α y ξ ≤ 3*(ξ ⬝ᵥ ξ)/2 := by
  obtain ⟨H,P,L,_,axis⟩ := strongQS_axis_physical_laplacian ho he hq
  let α := tokamakEliminationAlpha B H P
  let η := tokamakEliminationEta B H P L
  let E := tokamakLaplacianLower B (tokamakSystemScalar B α) (tokamakSystemVector B p α η)
    (tokamakSystemDivLower B p (tokamakEliminationM B p H P))
    (tokamakSystemCurlLower B p (tokamakEliminationM B p H P) (tokamakEliminationN B p H P L))
  refine ⟨α,η,E,?_⟩
  intro x hc crit
  obtain ⟨az,germ⟩ := axis x hc crit
  have mark := germ.self_of_nhds
  have ell := (tokamak_symbol_elliptic_near he mark.1 mark.2.1.continuousAt az).2
  obtain ⟨O,small,op,inO⟩ := mem_nhds_iff.mp (germ.and ell)
  refine ⟨az,O,inO,fun y hy => (small hy).1.1,?_,fun y hy => (small hy).2⟩
  have sb (y : V) (hy : y ∈ O) := smoothAt_of_near he.smoothB (subset_closure (small hy).1.1)
  have cv (y : V) (hy : y∈O) := covector_smooth he (small hy).1.1 (small hy).1.2.1 (small hy).1.2.2.1
  refine ⟨op,fun t y hy => (tokamak_physical_scalar_coefficients_smooth 1 (sb y hy) (cv y hy).1 t).contDiffWithinAt,
    fun i t y hy => (tokamak_physical_scalar_coefficients_smooth 0 (sb y hy) ((cv y hy).2 i) t).contDiffWithinAt,
    fun _ hy => (small hy).1.2.2.2.1.contDiffWithinAt,
    fun y hy => (paired_smooth (sb y hy) (small hy).1.2.2.2.1).contDiffWithinAt,
    fun _ hy => (small hy).1.2.1.contDiffWithinAt,?_⟩
  intro y hy a o
  let U := corrected (K a o) B p
  let s := scalarVariation (K a o) B p
  let v := grad (act B s) y
  let j : TokamakFirstJet := (U y,fderiv ℝ U y)
  obtain ⟨inside,_,_,_,eqns⟩ := (small hy).1
  have main := (eqns a o).1
  have two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨su,ss,_⟩ := tokamak_corrected_regular he (subset_closure inside) a o
  have db := (sb y hy).differentiableAt (by simp)
  have pair : s =ᶠ[𝓝 y] fun z => 2*(B z ⬝ᵥ U z) :=
    Filter.mem_of_superset (ho.isOpen.mem_nhds inside) fun z hz => scalar_eq_dot he hz a o
  constructor
  · rw [tokamak_physical_scalar_operator 1 _ db (ss.of_le two),one_mul]
    have h := tokamak_contracted_scalar_equation he inside (su.of_le two) pair (α y) (η y) v (E y j) main
    change tokamakLaplacian s y + 2 * α y / strength B y * (grad (totalPressure p B) y ⬝ᵥ v) = _
    rw [h]
    simp only [tokamakPairedLower,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.apply_apply,smul_eq_mul]
    change _ = 2*((B y ⬝ᵥ E y j)+(tokamakLaplacian B y ⬝ᵥ U y)) +
      4 * ∑ i : Fin 3, (fderiv ℝ B y (basisVec i) ⬝ᵥ fderiv ℝ U y (basisVec i))
    ring
  · intro i
    rw [tokamak_physical_scalar_operator 0 _ db (ss.of_le two),zero_mul,zero_add]
    have same := congrFun main i
    change tokamakLaplacian U y i = (principalTerm _ _ v _ _ _ _) i + E y j i at same
    rw [same]
    congr 1
    change (tokamakSystemScalar B α y • v - v ×₃ tokamakSystemVector B p α η y) i =
      (tokamakSystemScalar B α y • v + tokamakSystemVector B p α η y ×₃ v) i
    rw [← cross_anticomm v (tokamakSystemVector B p α η y),sub_eq_add_neg]

#print axioms strongQS_axis_second_order_patch
end QSR.Target
