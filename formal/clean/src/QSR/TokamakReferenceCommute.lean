import QSR.TokamakFlowAverage
import QSR.TokamakRigidTurn
import QSR.RotationVariation

/-! Local commutation for an actual angular chart and its physical inverse. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.TokamakTaylor QSR.Rotation QSR.RotationVariation
open Set Filter Function Matrix
open scoped ContDiff Topology

private theorem reference_at {X : Field} {A : Cyl → V} {G : V → Cyl} {b₀ : (ℝ × ℝ) → Cyl}
    {y : V} (right : A (G y) = y) (left : G ∘ A =ᶠ[𝓝 (G y)] id)
    (vel : (fun q => fderiv ℝ A q et) =ᶠ[𝓝 (G y)] X ∘ A)
    (da : ContDiffAt ℝ 2 A (G y)) (dg : DifferentiableAt ℝ G y)
    (db : DifferentiableAt ℝ b₀ (G y).2) (dx : DifferentiableAt ℝ X y) :
    variation X (tokamakFlowReference A G b₀) y = 0 := by
  let q := G y
  have df := da.differentiableAt (by norm_num)
  have dd := (da.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have dval := dd.clm_apply (db.comp q differentiableAt_snd)
  let H := fun p : Cyl => fderiv ℝ A p (b₀ p.2)
  have ginv : fderiv ℝ G y (fderiv ℝ A q et) = et := by
    have v := DFunLike.congr_fun (left.fderiv_eq (𝕜 := ℝ)) et
    rw [fderiv_comp q (right.symm ▸ dg) df, fderiv_id] at v
    simpa [q,right] using v
  have xp : X (A q) = fderiv ℝ A q et := vel.self_of_nhds.symm
  have dir : fderiv ℝ G y (X y) = et := by
    rwa [← xp,show A q = y from right] at ginv
  have fieldD : fderiv ℝ (tokamakFlowReference A G b₀) y (X y) =
      fderiv ℝ (fderiv ℝ A) q et (b₀ q.2) := by
    change fderiv ℝ (H ∘ G) y (X y) = _
    have dh : DifferentiableAt ℝ H (G y) := dval
    rw [fderiv_comp y dh dg]
    change fderiv ℝ H q (fderiv ℝ G y (X y)) = _
    rw [dir]
    change fderiv ℝ (fun p : Cyl => fderiv ℝ A p ((b₀ ∘ Prod.snd) p)) q et = _
    rw [fderiv_clm_apply dd (db.comp q differentiableAt_snd),fderiv_comp q db differentiableAt_snd,
      fderiv_snd]
    simp [et,q]
  have mixed : fderiv ℝ (fderiv ℝ A) q et (b₀ q.2) = fderiv ℝ X y (fderiv ℝ A q (b₀ q.2)) := by
    have eqn := DFunLike.congr_fun (vel.fderiv_eq (𝕜 := ℝ)) (b₀ q.2)
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ V et) ∘ fderiv ℝ A) q (b₀ q.2) = _ at eqn
    rw [fderiv_comp q (ContinuousLinearMap.apply ℝ V et).differentiableAt dd,
      fderiv_comp q (right.symm ▸ dx) df] at eqn
    rw [da.isSymmSndFDerivAt (by norm_num) et (b₀ q.2)]
    simpa [q,right] using eqn
  exact sub_eq_zero.mpr (fieldD.trans mixed)

/-- A genuine two-sided inverse of a chart whose time column is the ambient generator
transports all time-independent label fields to locally commuting physical fields. -/
theorem tokamak_reference_commutes {X : Field} {A : Cyl → V} {G : V → Cyl} {b₀ : (ℝ × ℝ) → Cyl}
    {x : V} (da : ContDiffAt ℝ 2 A (G x)) (dg : ContDiffAt ℝ 1 G x)
    (db : ContDiffAt ℝ 1 b₀ (G x).2) (dx : ContDiffAt ℝ 1 X x)
    (left : G ∘ A =ᶠ[𝓝 (G x)] id) (right : A ∘ G =ᶠ[𝓝 x] id)
    (vel : (fun q => fderiv ℝ A q et) =ᶠ[𝓝 (G x)] X ∘ A) :
    variation X (tokamakFlowReference A G b₀) =ᶠ[𝓝 x] 0 := by
  have cg := dg.continuousAt
  filter_upwards [cg.eventually (da.eventually (by norm_num)),dg.eventually (by norm_num),
    (continuousAt_snd.comp cg).eventually (db.eventually (by norm_num)),dx.eventually (by norm_num),
    cg.eventually (eventually_eventually_nhds.mpr left),right,
    cg.eventually (eventually_eventually_nhds.mpr vel)] with y ha hg hb hx hl hr hv
  exact reference_at hr hl hv ha (hg.differentiableAt le_rfl) (hb.differentiableAt le_rfl)
    (hx.differentiableAt le_rfl)

private theorem rotated_column {m : (ℝ × ℝ) → V} {o v : V} {q : Cyl}
    (da : DifferentiableAt ℝ (fun p : Cyl => o + tokamakTurn v p.1 (m p.2)) q) :
    fderiv ℝ (fun p : Cyl => o + tokamakTurn v p.1 (m p.2)) q et =
      K v o (o + tokamakTurn v q.1 (m q.2)) := by
  have arg : HasDerivAt (fun t : ℝ => (t,q.2)) et q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have turn := tokamakTurn_path v (m q.2) q.1
  have path := da.hasFDerivAt.comp_hasDerivAt q.1 arg
  have same := path.unique (turn.const_add o)
  simpa [K] using same

/-- In the explicit exponential rotation chart the velocity hypothesis is automatic. -/
theorem tokamak_rotating_reference_commutes {v o x : V} {G : V → Cyl} {b₀ : (ℝ × ℝ) → Cyl}
    {m : (ℝ × ℝ) → V} :
    let A := fun p : Cyl => o + tokamakTurn v p.1 (m p.2)
    ContDiffAt ℝ 2 A (G x) → ContDiffAt ℝ 1 G x → ContDiffAt ℝ 1 b₀ (G x).2 →
    G ∘ A =ᶠ[𝓝 (G x)] id → A ∘ G =ᶠ[𝓝 x] id →
    variation (K v o) (tokamakFlowReference A G b₀) =ᶠ[𝓝 x] 0 := by
  intro A da dg db left right
  have dx : ContDiffAt ℝ 1 (K v o) x :=
    (crossCLM v).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  apply tokamak_reference_commutes da dg db dx left right
  filter_upwards [da.eventually (by norm_num)] with p hp
  exact rotated_column (hp.differentiableAt (by norm_num))

/-- Direct compatibility with the actual averaged map and its inverse at the mark. -/
theorem tokamak_flow_average_reference_commutes {v o : V} {G : V → Cyl} {b₀ : (ℝ × ℝ) → Cyl}
    {F : Cyl → V} {T : ℝ} {z : Cyl} :
    let A := tokamakFlowAverage T (tokamakTurnEquiv v) o F
    G (A z) = z → ContDiffAt ℝ 2 A z → ContDiffAt ℝ 1 G (A z) → ContDiffAt ℝ 1 b₀ z.2 →
    (∀ᶠ q in 𝓝 z, G (A q) = q) → (∀ᶠ y in 𝓝 (A z), A (G y) = y) →
    variation (K v o) (tokamakFlowReference A G b₀) =ᶠ[𝓝 (A z)] 0 := by
  intro A mark da dg db left right
  apply tokamak_rotating_reference_commutes (m := tokamakFlowMean T (tokamakTurnEquiv v) o F)
  · exact mark.symm ▸ da
  · exact dg
  · exact mark.symm ▸ db
  · exact mark.symm ▸ left
  · exact right

#print axioms tokamak_reference_commutes
#print axioms tokamak_rotating_reference_commutes
#print axioms tokamak_flow_average_reference_commutes
end QSR.Target
