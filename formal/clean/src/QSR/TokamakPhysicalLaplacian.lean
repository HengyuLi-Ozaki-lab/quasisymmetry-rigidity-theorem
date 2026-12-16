import QSR.TokamakCorrectedSystem
import QSR.TokamakDivCurlLaplacian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Physical Laplacian of the corrected rotation field. Its entire remainder is a
smooth linear map on the value and the first Cartesian derivative of the field. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport QSR.Current
open QSR.VacuumRank QSR.Rotation QSR.RotationCurl QSR.RotationVariation Matrix Set Filter Function
open scoped ContDiff Topology
open private curlL current_eq from QSR.Current

abbrev TokamakFirstJet := V × (V →L[ℝ] V)

/-- Differentiate the pointwise action of a smooth operator M on U, as a linear map
of j=(U,DU). Output applied in direction v is M (DU v) + (DM v) U. -/
def tokamakAppliedJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : V → V →L[ℝ] E) (x : V) : TokamakFirstJet →L[ℝ] (V →L[ℝ] E) :=
  ((ContinuousLinearMap.compL ℝ V V E) (M x)).comp (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V)) +
    (fderiv ℝ M x).flip.comp (ContinuousLinearMap.fst ℝ V (V →L[ℝ] V))

/-- Physical value of B(s), when s=2 B·U, on a first jet of U. -/
def tokamakScalarJet (B : Field) (x : V) : TokamakFirstJet →L[ℝ] ℝ :=
  (2:ℝ) • ((dotCLM (fderiv ℝ B x (B x))).comp (ContinuousLinearMap.fst ℝ V (V →L[ℝ] V)) +
    (dotCLM (B x)).comp ((ContinuousLinearMap.apply ℝ V (B x)).comp (ContinuousLinearMap.snd ℝ V (V →L[ℝ] V))))

def tokamakLaplacianLower (B : Field) (c : Scalar) (Vp : Field)
    (d₀ : V → V →L[ℝ] ℝ) (C₀ : V → V →L[ℝ] V) (x : V) : TokamakFirstJet →L[ℝ] V :=
  (tokamakScalarJet B x).smulRight (grad c x - current Vp x) +
    coordGradient.comp (tokamakAppliedJet d₀ x) - curlL.comp (tokamakAppliedJet C₀ x)

theorem tokamak_applied_jet_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : V → V →L[ℝ] E} {U : Field} {x : V} (dm : DifferentiableAt ℝ M x)
    (du : DifferentiableAt ℝ U x) :
    tokamakAppliedJet M x (U x,fderiv ℝ U x) = fderiv ℝ (fun y => M y (U y)) x := by
  rw [fderiv_clm_apply dm du]
  rfl

theorem tokamak_scalar_jet_eq {B U : Field} {s : Scalar} {x : V}
    (db : DifferentiableAt ℝ B x) (du : DifferentiableAt ℝ U x)
    (sg : s =ᶠ[𝓝 x] fun y => 2 * (B y ⬝ᵥ U y)) :
    tokamakScalarJet B x (U x,fderiv ℝ U x) = act B s x := by
  let f := fun y => dotCLM (B y) (U y)
  have df : DifferentiableAt ℝ f x := (dotCLM.differentiableAt.comp x db).clm_apply du
  change _ = fderiv ℝ s x (B x)
  rw [sg.fderiv_eq]
  change _ = fderiv ℝ (fun y => 2*f y) x (B x)
  rw [fderiv_const_mul df]
  change 2 * (_ + _) = 2 * (fderiv ℝ (fun y => dotCLM (B y) (U y)) x (B x))
  rw [dotCLM.fderiv_of_bilinear db du]
  change 2 * (fderiv ℝ B x (B x) ⬝ᵥ U x + B x ⬝ᵥ fderiv ℝ U x (B x)) =
    2 * (B x ⬝ᵥ fderiv ℝ U x (B x) + fderiv ℝ B x (B x) ⬝ᵥ U x)
  ring

private theorem operator_smooth_of_actions {A E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : V → A →L[ℝ] E} {x : V}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => M y v) x) : ContDiffAt ℝ ∞ M x := by
  let dim := Module.finrank ℝ A
  have hd : dim = Module.finrank ℝ (Fin dim → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let b := ContinuousLinearEquiv.ofFinrankEq hd
  let c := (b.arrowCongr (1 : E ≃L[ℝ] E)).trans (ContinuousLinearEquiv.piRing (Fin dim))
  rw [← id_comp M,← c.symm_comp_self]
  exact c.symm.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun _ => h _)

private theorem smooth_applied {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : V → V →L[ℝ] E} {x : V} (sM : ContDiffAt ℝ ∞ M x) :
    ContDiffAt ℝ ∞ (tokamakAppliedJet M) x := by
  apply operator_smooth_of_actions
  intro j
  apply operator_smooth_of_actions
  intro v
  change ContDiffAt ℝ ∞ (fun y => M y (j.2 v) + fderiv ℝ M y v j.1) x
  exact (sM.clm_apply contDiffAt_const).add
    (((sM.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem tokamak_laplacian_lower_smooth {B Vp : Field} {c : Scalar}
    {d₀ : V → V →L[ℝ] ℝ} {C₀ : V → V →L[ℝ] V} {x : V}
    (sb : ContDiffAt ℝ ∞ B x) (sc : ContDiffAt ℝ ∞ c x) (sv : ContDiffAt ℝ ∞ Vp x)
    (sd : ContDiffAt ℝ ∞ d₀ x) (sC : ContDiffAt ℝ ∞ C₀ x) :
    ContDiffAt ℝ ∞ (tokamakLaplacianLower B c Vp d₀ C₀) x := by
  have ds : ContDiffAt ℝ ∞ (tokamakScalarJet B) x := by
    have acc := (sb.fderiv_right (m := ∞) (by simp)).clm_apply sb
    have right := ((ContinuousLinearMap.apply ℝ V).contDiff.contDiffAt.comp x sb).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.snd ℝ V (V →L[ℝ] V)))
    exact contDiffAt_const.smul (((dotCLM.contDiff.contDiffAt.comp x acc).clm_comp contDiffAt_const).add
      ((dotCLM.contDiff.contDiffAt.comp x sb).clm_comp right))
  have dc : ContDiffAt ℝ ∞ (grad c) x := coordGradient.contDiff.contDiffAt.comp x
    (sc.fderiv_right (m := ∞) (by simp))
  have row := ds.smulRight (dc.sub (current_smoothAt sv))
  exact (row.add (contDiffAt_const.clm_comp (smooth_applied sd))).sub
    (contDiffAt_const.clm_comp (smooth_applied sC))

/-- Regularity of the actual corrected field, scalar, and transported scalar. -/
theorem tokamak_corrected_regular {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ closure Ω) (a o : V) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    ContDiffAt ℝ ∞ U x ∧ ContDiffAt ℝ ∞ s x ∧ ContDiffAt ℝ ∞ (act B s) x := by
  intro X U s
  have sb := smoothAt_of_near he.smoothB hx
  have sp := smoothAt_of_near he.smoothP hx
  have sx : ContDiffAt ℝ ∞ X x :=
    (crossCLM a).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have sh := (data_smooth sb).1
  have nz : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero _ hx)
  have ap : ContDiffAt ℝ ∞ (act X p) x := (sp.fderiv_right (m := ∞) (by simp)).clm_apply sx
  have ah : ContDiffAt ℝ ∞ (act X (strength B)) x := (sh.fderiv_right (m := ∞) (by simp)).clm_apply sx
  have w : ContDiffAt ℝ ∞ (variation X B) x := ((sb.fderiv_right (m := ∞) (by simp)).clm_apply sx).sub
    ((sx.fderiv_right (m := ∞) (by simp)).clm_apply sb)
  have ss : ContDiffAt ℝ ∞ s x := ah.add (contDiffAt_const.mul ap)
  exact ⟨w.add ((ap.div sh nz).smul sb),ss,(ss.fderiv_right (m := ∞) (by simp)).clm_apply sb⟩

/-- The two original first-order PDE germs give a second-order equation whose
remainder evaluates the explicit linear first-jet coefficient, and its contraction. -/
theorem tokamak_physical_laplacian_at {Ω : Set V} {B : Field} {p α η : Scalar}
    {D : V → V →L[ℝ] ℝ} {C : V → V →L[ℝ] V} {x : V} (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hx : x ∈ Ω) (a o : V) :
    let U := corrected (K a o) B p
    let v := act B (scalarVariation (K a o) B p)
    let c := tokamakSystemScalar B α
    let Vp := tokamakSystemVector B p α η
    let R := grad (totalPressure p B) x
    let rem := tokamakLaplacianLower B c Vp D C x (U x,fderiv ℝ U x)
    ContDiffAt ℝ ∞ c x → ContDiffAt ℝ ∞ Vp x → ContDiffAt ℝ ∞ D x → ContDiffAt ℝ ∞ C x →
    ((fun y => (fieldJet U y).trace) =ᶠ[𝓝 x] fun y => c y*v y+D y (U y)) →
    (current U =ᶠ[𝓝 x] fun y => v y • Vp y+C y (U y)) →
    tokamakLaplacian U x = principalTerm (B x) R (grad v x) (α x) (η x) (alongB B x) (strength B x) + rem ∧
    B x ⬝ᵥ tokamakLaplacian U x = -(α x / strength B x) * (R ⬝ᵥ grad v x) + B x ⬝ᵥ rem := by
  intro U v c Vp R rem sc sv sd sC divG curlG
  obtain ⟨su,_,dv⟩ := tokamak_corrected_regular he (subset_closure hx) a o
  have du : DifferentiableAt ℝ U x := su.differentiableAt (by simp)
  have dd := sd.differentiableAt (by simp)
  have dC := sC.differentiableAt (by simp)
  have vd : v x = tokamakScalarJet B x (U x,fderiv ℝ U x) :=
    (tokamak_scalar_jet_eq ((smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)) du
      (Filter.mem_of_superset (ho.isOpen.mem_nhds hx) fun y hy => scalar_eq_dot he hy a o)).symm
  have gradD : grad (fun y => D y (U y)) x = coordGradient (tokamakAppliedJet D x (U x,fderiv ℝ U x)) := by
    rw [tokamak_applied_jet_eq dd du]; rfl
  have curlC : current (fun y => C y (U y)) x = curlL (tokamakAppliedJet C x (U x,fderiv ℝ U x)) := by
    rw [current_eq,tokamak_applied_jet_eq dC du]; rfl
  have eqn := tokamak_laplacian_from_div_curl (U := U) (v := v)
    (su.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    (sv.differentiableAt (by simp)) (sc.differentiableAt (by simp)) (dv.differentiableAt (by simp))
    (dd.clm_apply du) (dC.clm_apply du) divG curlG
  have main : tokamakLaplacian U x = principalTerm (B x) R (grad v x) (α x) (η x) (alongB B x) (strength B x) + rem := by
    rw [eqn,vd,gradD,curlC]
    rfl
  refine ⟨main,?_⟩
  rw [main,dotProduct_add,(principal_contraction he hx (grad v x) (α x) (η x)).2]

/-- The original strong-QS data give a common first-jet coefficient on a neighbourhood
of every axis point. The equations there hold simultaneously for every rotation. -/
theorem strongQS_axis_physical_laplacian {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (H : ℝ) (P L : Plane → ℝ),
      let α := tokamakEliminationAlpha B H P
      let η := tokamakEliminationEta B H P L
      let M := tokamakEliminationM B p H P
      let N := tokamakEliminationN B p H P L
      let c := tokamakSystemScalar B α
      let Vp := tokamakSystemVector B p α η
      let D := tokamakSystemDivLower B p M
      let C := tokamakSystemCurlLower B p M N
      let E := tokamakLaplacianLower B c Vp D C
      0 < H ∧ ∀ x ∈ closure Ω, grad ψ x = 0 → α x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ ContDiffAt ℝ ∞ α y ∧ ContDiffAt ℝ ∞ η y ∧ ContDiffAt ℝ ∞ E y ∧
        ∀ a o : V, let U := corrected (K a o) B p
                   let v := act B (scalarVariation (K a o) B p)
                   let R := grad (totalPressure p B) y
                   let rem := E y (U y,fderiv ℝ U y)
                   tokamakLaplacian U y = principalTerm (B y) R (grad v y) (α y) (η y)
                     (alongB B y) (strength B y) + rem ∧
                   B y ⬝ᵥ tokamakLaplacian U y = -(α y / strength B y) * (R ⬝ᵥ grad v y) + B y ⬝ᵥ rem := by
  obtain ⟨H,P,L,hH,axis⟩ := strongQS_axis_corrected_system ho he hq
  refine ⟨H,P,L,hH,?_⟩
  intro x hx critical
  obtain ⟨zero,system⟩ := axis x hx critical
  refine ⟨zero,?_⟩
  filter_upwards [system,system.eventually_nhds] with y hy localSys
  obtain ⟨inside,sa,se,sc,sv,sd,sC,_⟩ := hy
  refine ⟨inside,sa,se,tokamak_laplacian_lower_smooth (smoothAt_of_near he.smoothB (subset_closure inside))
    sc sv sd sC,?_⟩
  intro a o
  exact tokamak_physical_laplacian_at ho he inside a o sc sv sd sC
    (localSys.mono fun z hz => (hz.2.2.2.2.2.2.2 a o).1) (localSys.mono fun z hz => (hz.2.2.2.2.2.2.2 a o).2)

#print axioms tokamak_applied_jet_eq
#print axioms tokamak_scalar_jet_eq
#print axioms tokamak_laplacian_lower_smooth
#print axioms tokamak_corrected_regular
#print axioms tokamak_physical_laplacian_at
#print axioms strongQS_axis_physical_laplacian
end QSR.Target
