import QSR.TokamakSmoothElimination

/-! The first-order corrected div/curl system with smooth, explicit physical coefficients. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport QSR.Current
open QSR.VacuumRank QSR.Rotation QSR.RotationCurl QSR.RotationVariation Matrix Set Filter Function Metric
open scoped ContDiff Topology

def tokamakSystemScalar (B : Field) (α : Scalar) (x : V) : ℝ :=
  -(α x * alongB B x / strength B x ^ 2)

def tokamakSystemVector (B : Field) (p α η : Scalar) (x : V) : V :=
  η x • B x + (α x / strength B x ^ 2) • (B x ×₃ grad (totalPressure p B) x)

def tokamakSystemDivLower (B : Field) (p : Scalar) (M : V → V →L[ℝ] ℝ) (x : V) : V →L[ℝ] ℝ :=
  (-(1 / strength B x)) • fderiv ℝ p x - (alongB B x / strength B x ^ 2) • M x

def tokamakSystemCurlLower (B : Field) (p : Scalar) (M N : V → V →L[ℝ] ℝ) (x : V) : V →L[ℝ] V :=
  currentRatio B x • ContinuousLinearMap.id ℝ V + (N x).smulRight (B x) -
    (1 / strength B x) • crossCLM (grad p x) -
    (2 / strength B x ^ 2) • (dotCLM (B x)).smulRight (B x ×₃ grad p x) +
    (1 / strength B x ^ 2) • (M x).smulRight (B x ×₃ grad (totalPressure p B) x)

/-- Exact divergence and curl after substituting the two smooth-profile elimination identities. -/
theorem tokamak_corrected_system_at {Ω : Set V} {B : Field} {p α η : Scalar} {M N : V → V →L[ℝ] ℝ}
    (ho : Domain Ω) (he : Equilibrium Ω B p) {x : V} (hx : x ∈ Ω) (a o : V) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    let v := act B s x
    act X p x = α x * v + M x (U x) → act X (currentRatio B) x = η x * v + N x (U x) →
    (fieldJet U x).trace = tokamakSystemScalar B α x * v + tokamakSystemDivLower B p M x (U x) ∧
    current U x = v • tokamakSystemVector B p α η x + tokamakSystemCurlLower B p M N x (U x) := by
  intro X U s v y z
  constructor
  · rw [corrected_divergence ho he hx a o,y]
    change -(act U p x) / strength B x - (α x * v + M x (U x)) * alongB B x / strength B x ^ 2 = _
    change _ = -(α x * alongB B x / strength B x ^ 2) * v +
      (-(1 / strength B x) * act U p x - (alongB B x / strength B x ^ 2) * M x (U x))
    ring
  · rw [corrected_curl ho he hx a o,y,z,scalar_eq_dot he hx a o,← cross_anticomm (grad p x) (corrected (K a o) B p x)]
    change _ = v • (η x • B x + (α x / strength B x ^ 2) • (B x ×₃ grad (totalPressure p B) x)) +
      (currentRatio B x • U x + N x (U x) • B x - (1 / strength B x) • (grad p x ×₃ U x) -
        (2 / strength B x ^ 2) • ((B x ⬝ᵥ U x) • (B x ×₃ grad p x)) +
        (1 / strength B x ^ 2) • (M x (U x) • (B x ×₃ grad (totalPressure p B) x)))
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring

theorem tokamak_corrected_system_coefficients_smooth {Ω : Set V} {B : Field} {p α η : Scalar}
    {M N : V → V →L[ℝ] ℝ} (he : Equilibrium Ω B p) {x : V} (hx : x ∈ closure Ω)
    (ha : ContDiffAt ℝ ∞ α x) (hη : ContDiffAt ℝ ∞ η x)
    (hm : ContDiffAt ℝ ∞ M x) (hn : ContDiffAt ℝ ∞ N x) :
    ContDiffAt ℝ ∞ (tokamakSystemScalar B α) x ∧ ContDiffAt ℝ ∞ (tokamakSystemVector B p α η) x ∧
    ContDiffAt ℝ ∞ (tokamakSystemDivLower B p M) x ∧ ContDiffAt ℝ ∞ (tokamakSystemCurlLower B p M N) x := by
  have sb := smoothAt_of_near he.smoothB hx
  have sp := smoothAt_of_near he.smoothP hx
  have h := (data_smooth sb).1
  have g := (data_smooth sb).2.1
  have nz : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero _ hx)
  have nz₂ := pow_ne_zero 2 nz
  have gradS {f : Scalar} (sf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (grad f) x :=
    coordGradient.contDiff.contDiffAt.comp x (sf.fderiv_right (m := ∞) (by simp))
  have rt : ContDiffAt ℝ ∞ (currentRatio B) x :=
    ((dotCLM.contDiff.contDiffAt.comp x (current_smoothAt sb)).clm_apply sb).div h nz
  have total : ContDiffAt ℝ ∞ (totalPressure p B) x := (contDiffAt_const.mul sp).add h
  have cp := (crossCLM.contDiff.contDiffAt.comp x sb).clm_apply (gradS sp)
  have ct := (crossCLM.contDiff.contDiffAt.comp x sb).clm_apply (gradS total)
  have right {A : V → V →L[ℝ] ℝ} {b : Field} (sA : ContDiffAt ℝ ∞ A x) (sB : ContDiffAt ℝ ∞ b x) :
      ContDiffAt ℝ ∞ (fun z => (A z).smulRight (b z)) x := by
    change ContDiffAt ℝ ∞ (fun z => (ContinuousLinearMap.smulRightL ℝ V V) (A z) (b z)) x
    exact (((ContinuousLinearMap.smulRightL ℝ V V).contDiff.contDiffAt.comp x sA).clm_apply sB)
  refine ⟨((ha.mul g).div (h.pow 2) nz₂).neg,
    (hη.smul sb).add ((ha.div (h.pow 2) nz₂).smul ct),?_,?_⟩
  · exact (((contDiffAt_const.div h nz).neg).smul (sp.fderiv_right (m := ∞) (by simp))).sub
      ((g.div (h.pow 2) nz₂).smul hm)
  · exact ((((rt.smul contDiffAt_const).add (right hn sb)).sub
      ((contDiffAt_const.div h nz).smul (crossCLM.contDiff.contDiffAt.comp x (gradS sp)))).sub
      ((contDiffAt_const.div (h.pow 2) nz₂).smul (right (dotCLM.contDiff.contDiffAt.comp x sb) cp))).add
      ((contDiffAt_const.div (h.pow 2) nz₂).smul (right hm ct))

/-- The same neighbourhood of any point of the magnetic axis supports the corrected
div/curl system for every Euclidean rotation. All zeroth-order operators are smooth
and linear in the value of the corrected field. -/
theorem strongQS_axis_corrected_system {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (H : ℝ) (P L : Plane → ℝ),
      let α := tokamakEliminationAlpha B H P
      let η := tokamakEliminationEta B H P L
      let M := tokamakEliminationM B p H P
      let N := tokamakEliminationN B p H P L
      let c := tokamakSystemScalar B α
      let Vp := tokamakSystemVector B p α η
      let d₀ := tokamakSystemDivLower B p M
      let C₀ := tokamakSystemCurlLower B p M N
      0 < H ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → α x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ ContDiffAt ℝ ∞ α y ∧ ContDiffAt ℝ ∞ η y ∧
        ContDiffAt ℝ ∞ c y ∧ ContDiffAt ℝ ∞ Vp y ∧ ContDiffAt ℝ ∞ d₀ y ∧ ContDiffAt ℝ ∞ C₀ y ∧
        ∀ a o : V, let X := K a o
                   let U := corrected X B p
                   let v := act B (scalarVariation X B p) y
                   (fieldJet U y).trace = c y * v + d₀ y (U y) ∧ current U y = v • Vp y + C₀ y (U y) := by
  obtain ⟨H,_,P,L,hH,_,_,_,axis⟩ := strongQS_axis_smooth_elimination ho he hq
  refine ⟨H,P,L,hH,?_⟩
  intro x hx critical
  obtain ⟨_,vanishes,base⟩ := axis x hx critical
  refine ⟨vanishes,?_⟩
  filter_upwards [base] with y hy
  obtain ⟨inside,_,_,_,sa,se,sm,sn,rel⟩ := hy
  obtain ⟨sc,sv,sd,sC⟩ := tokamak_corrected_system_coefficients_smooth he (subset_closure inside) sa se sm sn
  exact ⟨inside,sa,se,sc,sv,sd,sC,fun a o =>
    tokamak_corrected_system_at ho he inside a o (rel a o).1 (rel a o).2⟩

#print axioms tokamak_corrected_system_at
#print axioms tokamak_corrected_system_coefficients_smooth
#print axioms strongQS_axis_corrected_system
end QSR.Target
