import QSR.TokamakRelabel

/-! Physical normal components of the magnetic field, obtained from the
observations of the same original generator chart. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport QSR.VacuumRank
open Matrix Function Set Filter
open scoped Topology ContDiff

def tokamakReferenceR (v : Plane → Cyl) (q : Cyl) : ℝ := (v q.2).2.1
def tokamakReferenceT (R : ℝ) (v : Plane → Cyl) (q : Cyl) : ℝ := (R+q.2.1)*(v q.2).1
def tokamakReferenceZ (v : Plane → Cyl) (q : Cyl) : ℝ := (v q.2).2.2

/-- The two normal components of the original magnetic velocity in label
coordinates are the two measured magnetic rates, at every point of the patch. -/
theorem tokamak_flow_normal_velocity_observed {Ω : Set V} {B u : Field} {p : Scalar}
    {I : Set ℝ} {D : Set Plane} {F : Cyl → V} {b₀ : Plane → Cyl} {H : ℝ}
    (he : Equilibrium Ω B p) (patch : GeneratorFlowPatch Ω u I D F)
    (labels : ∀ q ∈ I ×ˢ D, magneticLabels B H (F q) = q.2)
    (push : ∀ q ∈ I ×ˢ D, fderiv ℝ F q (b₀ q.2) = B (F q)) {q : Cyl} (hq : q ∈ I ×ˢ D) :
    (b₀ q.2).2 = observedVelocity B (F q) := by
  have sm := smoothAt_of_near he.smoothB (subset_closure (patch.inside q hq))
  obtain ⟨strengthSm,alongSm,_⟩ := data_smooth sm
  have lab : DifferentiableAt ℝ (magneticLabels B H) (F q) :=
    ((strengthSm.differentiableAt (by simp)).sub_const H).prodMk (alongSm.differentiableAt (by simp))
  have germ : magneticLabels B H ∘ F =ᶠ[𝓝 q] Prod.snd :=
    Filter.mem_of_superset ((patch.timeOpen.prod patch.labelsOpen).mem_nhds hq) fun z hz => labels z hz
  have e := DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) (b₀ q.2)
  rw [fderiv_comp q lab ((patch.regular q hq).differentiableAt (by norm_num)),fderiv_snd] at e
  change fderiv ℝ (magneticLabels B H) (F q) (fderiv ℝ F q (b₀ q.2)) = (b₀ q.2).2 at e
  rw [push q hq,magneticLabels_velocity sm H] at e
  exact e.symm

/-- The reference coefficients and normal-matrix witnesses used by the
averaged physical chart. All are attached to the one lifted velocity v. -/
structure TokamakNormalReferenceData (D : Set Plane) (R : ℝ) (v : Plane → Cyl) (B₀ : ℝ) where
  brSmooth : ContDiffOn ℝ ∞ (tokamakReferenceR v) (univ ×ˢ D)
  btSmooth : ContDiffOn ℝ ∞ (tokamakReferenceT R v) (univ ×ˢ D)
  bzSmooth : ContDiffOn ℝ ∞ (tokamakReferenceZ v) (univ ×ˢ D)
  refFixed : ∀ w ∈ D, ∀ t : ℝ, tokamakReferenceR v (t,w) = tokamakReferenceR v (0,w) ∧
    tokamakReferenceT R v (t,w) = tokamakReferenceT R v (0,w) ∧ tokamakReferenceZ v (t,w) = tokamakReferenceZ v (0,w)
  axialSpeed : B₀ ≠ 0
  axisField : ∀ t : ℝ, tokamakReferenceR v (t,0) = 0 ∧ tokamakReferenceT R v (t,0) = B₀ ∧ tokamakReferenceZ v (t,0) = 0
  C : M
  L : M
  μ : ℝ
  nonsingular : C.det ≠ 0
  frequency : μ ≠ 0
  normalMatrix : L = C * (μ • (!![0,-1;1,0] : M)) * C⁻¹
  normalField : ∀ t w, transverseTerm 1 (tokamakReferenceR v) t w = linR L w ∧
    transverseTerm 1 (tokamakReferenceZ v) t w = linZ L w
  traceZero : L.trace = 0
  positiveDet : 0 < L.det

/-- Original-field specialization on any one generator chart and one true
smooth geometric normal-coordinate inverse. Its magnetic push and observation
labels are the only field-coordinate input. -/
theorem tokamak_normal_reference_from_flow {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {I : Set ℝ} {A D : Set Plane} {F : Cyl → V} {b₀ : Plane → Cyl} {H : ℝ}
    (patch : GeneratorFlowPatch Ω u I A F) (a0 : (0 : Plane) ∈ A) (crit : grad ψ (F (0,0)) = 0)
    (labels : ∀ q ∈ I ×ˢ A, magneticLabels B H (F q) = q.2)
    (push : ∀ q ∈ I ×ˢ A, fderiv ℝ F q (b₀ q.2) = B (F q)) (mag : ContDiffOn ℝ ∞ b₀ A)
    {speed R : ℝ} (speedN : speed ≠ 0) (rP : 0 < R) {δ : Plane → ℝ} {P S : Plane → Plane}
    (dOpen : IsOpen D) (d0 : (0 : Plane) ∈ D) (maps : MapsTo S D A) (p0 : P 0 = 0) (s0 : S 0 = 0)
    (smoothP : ∀ w ∈ D, ContDiffAt ℝ ∞ P (S w)) (smoothS : ContDiffOn ℝ ∞ S D)
    (phase : ∀ w ∈ D, ContDiffAt ℝ ∞ δ (S w)) (left : S ∘ P =ᶠ[𝓝 0] id) (right : P ∘ S =ᶠ[𝓝 0] id) :
    Nonempty (TokamakNormalReferenceData D R (tokamakLiftVelocity speed δ P S b₀) (R*speed*(b₀ 0).1)) := by
  let v := tokamakLiftVelocity speed δ P S b₀
  let sectionMap := fun w : Plane => F (0,w)
  have at0 : ((0:ℝ),(0:Plane)) ∈ I ×ˢ A := ⟨patch.zeroMem,a0⟩
  have measured (w : Plane) (hw : w ∈ A) : (b₀ w).2 = observedVelocity B (sectionMap w) :=
    tokamak_flow_normal_velocity_observed he patch labels push (q := (0,w)) ⟨patch.zeroMem,hw⟩
  have lab : magneticLabels B H ∘ sectionMap =ᶠ[𝓝 0] id :=
    Filter.mem_of_superset (patch.labelsOpen.mem_nhds a0) fun w hw => labels (0,w) ⟨patch.zeroMem,hw⟩
  have ds : DifferentiableAt ℝ sectionMap 0 :=
    ((patch.regular _ at0).differentiableAt (by norm_num)).comp 0 (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) (0:Plane)).differentiableAt
  have sD (w : Plane) (hw : w ∈ D) := smoothS.contDiffAt (dOpen.mem_nhds hw)
  have sP0 : ContDiffAt ℝ ∞ P 0 := by simpa only [s0] using smoothP 0 d0
  have dP := sP0.differentiableAt (by simp)
  have dS := (sD 0 d0).differentiableAt (by simp)
  have si : HasFDerivAt S (fderiv ℝ S 0) (P 0) := by rw [p0]; exact dS.hasFDerivAt
  have pi : HasFDerivAt P (fderiv ℝ P 0) (S 0) := by rw [s0]; exact dP.hasFDerivAt
  have leq := ((si.comp 0 dP.hasFDerivAt).congr_of_eventuallyEq left.symm).unique (hasFDerivAt_id 0)
  have req := ((pi.comp 0 dS.hasFDerivAt).congr_of_eventuallyEq right.symm).unique (hasFDerivAt_id 0)
  let C := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ P 0) (fderiv ℝ S 0) (DFunLike.congr_fun leq) (DFunLike.congr_fun req)
  have sW : ContDiffAt ℝ 2 P 0 := sP0.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨η,neg,law⟩ := observed_reparametrization_gives_normal_matrix ho he hq
  have obs := law sectionMap H (patch.inside _ at0) crit ds lab P S C sW dP.hasFDerivAt
  rw [p0] at obs
  have result := obs s0 dS right
  let W := fun w : Plane => fderiv ℝ P (S w) (observedVelocity B (sectionMap (S w)))
  have eqW : (fun w => (v w).2) =ᶠ[𝓝 0] W := by
    filter_upwards [dOpen.mem_nhds d0] with w hw
    change fderiv ℝ P (S w) (b₀ (S w)).2 = _
    rw [measured (S w) (maps hw)]
  obtain ⟨zero,diff,_,tr,det,J,jn,conj⟩ := result
  change W 0 = 0 at zero
  change DifferentiableAt ℝ W 0 at diff
  let L := planeMatrix (fderiv ℝ W 0)
  have smV (w : Plane) (hw : w ∈ D) : ContDiffAt ℝ ∞ v w := by
    have ms := (mag.contDiffAt (patch.labelsOpen.mem_nhds (maps hw))).comp w (sD w hw)
    have dδ := ((phase w hw).fderiv_right (m := ∞) (by simp)).comp w (sD w hw)
    have dP' := ((smoothP w hw).fderiv_right (m := ∞) (by simp)).comp w (sD w hw)
    exact ((contDiffAt_const.mul ms.fst).add (dδ.clm_apply ms.snd)).prodMk (dP'.clm_apply ms.snd)
  have rSm (q : Cyl) (hw : q.2 ∈ D) : ContDiffAt ℝ ∞ (tokamakReferenceR v) q :=
    ((smV q.2 hw).comp q contDiffAt_snd).snd.fst
  have zSm (q : Cyl) (hw : q.2 ∈ D) : ContDiffAt ℝ ∞ (tokamakReferenceZ v) q :=
    ((smV q.2 hw).comp q contDiffAt_snd).snd.snd
  have norm0 : (b₀ 0).2 = 0 := by
    obtain ⟨g0,w0,_⟩ := QSR.GermFlux.axis_observations ho he hq (patch.inside _ at0) crit
    exact (measured 0 a0).trans (Prod.ext g0 w0)
  have firstN : (b₀ 0).1 ≠ 0 := by
    intro bad
    have z : b₀ 0 = 0 := Prod.ext bad norm0
    have falseB := push _ at0
    change fderiv ℝ F (0,0) (b₀ 0) = B (F (0,0)) at falseB
    rw [z,map_zero] at falseB
    exact he.nonzero _ (subset_closure (patch.inside _ at0)) falseB.symm
  have v₀ : v 0 = (speed*(b₀ 0).1,0) := by simp [v,tokamakLiftVelocity,s0,norm0]
  refine ⟨{brSmooth := fun q h => (rSm q h.2).contDiffWithinAt
           btSmooth := ?_
           bzSmooth := fun q h => (zSm q h.2).contDiffWithinAt
           refFixed := fun _ _ _ => ⟨rfl,rfl,rfl⟩
           axialSpeed := mul_ne_zero (mul_ne_zero rP.ne' speedN) firstN
           axisField := ?_
           C := J, L := L, μ := Real.sqrt (-η), nonsingular := jn,
           frequency := (Real.sqrt_pos.mpr (neg_pos.mpr neg)).ne',normalMatrix := conj,
           normalField := ?_,traceZero := tr,positiveDet := ?_}⟩
  · intro q h
    exact ((contDiffAt_const.add contDiffAt_snd.fst).mul (((smV q.2 h.2).comp q contDiffAt_snd).fst)).contDiffWithinAt
  · intro t
    change (v 0).2.1 = 0 ∧ (R+0)*(v 0).1 = R*speed*(b₀ 0).1 ∧ (v 0).2.2 = 0
    rw [v₀]
    simp [mul_assoc]
  · intro t w
    have actual : HasFDerivAt (fun w : Plane => (tokamakReferenceR v (t,w),tokamakReferenceZ v (t,w))) (fderiv ℝ W 0) 0 :=
      diff.hasFDerivAt.congr_of_eventuallyEq eqW
    exact normal_first_terms_of_slice_derivative ((rSm (t,0) d0).differentiableAt (by simp))
      ((zSm (t,0) d0).differentiableAt (by simp)) actual w
  · exact (show L.det = -η from det) ▸ neg_pos.mpr neg

#print axioms tokamak_flow_normal_velocity_observed
#print axioms tokamak_normal_reference_from_flow
end QSR.Target
