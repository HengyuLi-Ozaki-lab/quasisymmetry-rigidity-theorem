import QSR.TokamakClock
import QSR.TokamakFlowFirstJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The actual period average of a rotating chart and its full first jet. -/
noncomputable section
namespace QSR.TokamakTaylor
open QSR.LocalJet QSR.Target QSR.CircleElimination Filter Function Set MeasureTheory
open scoped Topology ContDiff Interval

/-- Mean physical displacement from the rotation centre in the rotating frame. -/
def tokamakFlowMean (T : ℝ) (R : ℝ → V ≃L[ℝ] V) (o : V) (F : Cyl → V) (w : Plane) : V :=
  T⁻¹ • ∫ s in (0:ℝ)..T, (R s).symm (F (s,w)-o)

/-- Return the averaged section to the physical angular frame at time t. -/
def tokamakFlowAverage (T : ℝ) (R : ℝ → V ≃L[ℝ] V) (o : V) (F : Cyl → V) (q : Cyl) : V :=
  o + R q.1 (tokamakFlowMean T R o F q.2)

/-- At every point of the centre line the true period average has the same value
and the same full first derivative as the original chart. Only the original
chart's label columns and centre values are transported in the hypotheses. -/
theorem tokamak_flow_average_first_jet {J : Set ℝ} {D : Set Plane} {T : ℝ}
    (oj : IsOpen J) (od : IsOpen D) (cv : Convex ℝ J) (j₀ : 0 ∈ J) (jT : T ∈ J)
    (hT : T ≠ 0) (d₀ : (0 : Plane) ∈ D) {F : Cyl → V} (sF : ContDiffOn ℝ ∞ F (J ×ˢ D))
    (R : ℝ → V ≃L[ℝ] V) (sR : ContDiffOn ℝ ∞ (fun t => (R t : V →L[ℝ] V)) J)
    (o x : V) (orbit : ∀ t ∈ J, F (t,0)-o = R t (x-o))
    (columns : ∀ t ∈ J, ∀ v : Plane, fderiv ℝ F (t,0) (0,v) = R t (fderiv ℝ F (0,0) (0,v))) :
    let m := tokamakFlowMean T R o F
    let A := tokamakFlowAverage T R o F
    m 0 = x-o ∧ HasFDerivAt m ((fderiv ℝ F (0,0)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) 0 ∧
      ContDiffOn ℝ ∞ m D ∧ ContDiffOn ℝ ∞ A (J ×ˢ D) ∧
      ∀ t ∈ J, A (t,0) = F (t,0) ∧ fderiv ℝ A (t,0) = fderiv ℝ F (t,0) := by
  let m := tokamakFlowMean T R o F
  let A := tokamakFlowAverage T R o F
  let L := (fderiv ℝ F (0,0)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  let G : Plane × ℝ → V := fun q => (R q.2).symm (F (q.2,q.1)-o)
  let partialMap (s : ℝ) := (fderiv ℝ G (0,s)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have seg := cv.ordConnected.uIcc_subset j₀ jT
  have fSm (q : Cyl) (hq : q ∈ J ×ˢ D) := sF.contDiffAt ((oj.prod od).mem_nhds hq)
  have rSm (t : ℝ) (ht : t ∈ J) := sR.contDiffAt (oj.mem_nhds ht)
  have iSm (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ ∞ (fun s => ((R s).symm : V →L[ℝ] V)) t := by
    simp_rw [← ContinuousLinearMap.inverse_equiv]
    exact (contDiffAt_map_inverse (R t)).comp t (rSm t ht)
  have gSm (w : Plane) (hw : w ∈ D) (s : ℝ) (hs : s ∈ uIcc 0 T) :
      ContDiffAt ℝ ∞ G (w,s) := by
    have inv : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => ((R q.2).symm : V →L[ℝ] V)) (w,s) :=
      (iSm s (seg hs)).comp (w,s) contDiffAt_snd
    have flow : ContDiffAt ℝ ∞ (fun q : Plane × ℝ => F (q.2,q.1)) (w,s) :=
      (fSm _ ⟨seg hs,hw⟩).comp (w,s) (contDiffAt_snd.prodMk contDiffAt_fst)
    exact inv.clm_apply (flow.sub contDiffAt_const)
  have avgConst {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (w : W) :
      T⁻¹ • (∫ _s in (0:ℝ)..T, w) = w := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hT, one_smul]
  have m0 : m 0 = x-o := by
    change T⁻¹ • (∫ s in (0:ℝ)..T, (R s).symm (F (s,0)-o)) = x-o
    rw [intervalIntegral.integral_congr (g := fun _ => x-o) (fun s hs => by
      rw [orbit s (seg hs),ContinuousLinearEquiv.symm_apply_apply])]
    exact avgConst _
  have dG (s : ℝ) (hs : s ∈ uIcc 0 T) : partialMap s = L := by
    have first : HasFDerivAt (fun w : Plane => G (w,s)) (partialMap s) 0 :=
      ((gSm 0 d₀ s hs).differentiableAt (by simp)).hasFDerivAt.comp (f := fun w : Plane => (w,s)) (0:Plane)
        (hasFDerivAt_prodMk_left (0:Plane) s)
    have second := ((R s).symm : V →L[ℝ] V).hasFDerivAt.comp (0:Plane)
      ((((fSm _ ⟨seg hs,d₀⟩).differentiableAt (by simp)).hasFDerivAt.comp (0:Plane)
        (hasFDerivAt_prodMk_right s (0:Plane))).sub_const o)
    calc
      partialMap s = _ := first.unique second
      _ = L := by
        apply ContinuousLinearMap.ext
        intro v
        change (R s).symm (fderiv ℝ F (s,0) (0,v)) = fderiv ℝ F (0,0) (0,v)
        rw [columns s (seg hs),ContinuousLinearEquiv.symm_apply_apply]
  have dm : HasFDerivAt m L 0 := by
    have h := (clock_integral_partial od gSm d₀).const_smul (c := T⁻¹)
    change HasFDerivAt m (T⁻¹ • ∫ s in (0:ℝ)..T, partialMap s) 0 at h
    rw [intervalIntegral.integral_congr dG, avgConst] at h
    exact h
  have ms (w : Plane) (hw : w ∈ D) : ContDiffAt ℝ ∞ m w :=
    (tokamak_fixed_interval_integral_smooth od gSm hw).const_smul T⁻¹
  have asmooth (q : Cyl) (hq : q ∈ J ×ˢ D) : ContDiffAt ℝ ∞ A q :=
    contDiffAt_const.add (((rSm q.1 hq.1).comp q contDiffAt_fst).clm_apply
      ((ms q.2 hq.2).comp q contDiffAt_snd))
  have values (s : ℝ) (hs : s ∈ J) : A (s,0) = F (s,0) := by
    change o + R s (m 0) = F (s,0)
    rw [m0,← orbit s hs]
    abel
  refine ⟨m0, dm, fun w hw => (ms w hw).contDiffWithinAt,
    fun q hq => (asmooth q hq).contDiffWithinAt, fun s hs => ⟨values s hs,?_⟩⟩
  have dA := ((asmooth (s,0) ⟨hs,d₀⟩).differentiableAt (by simp)).hasFDerivAt
  have dF := ((fSm (s,0) ⟨hs,d₀⟩).differentiableAt (by simp)).hasFDerivAt
  have alongTime : (fun t : ℝ => A (t,0)) =ᶠ[𝓝 s] fun t => F (t,0) :=
    Filter.mem_of_superset (oj.mem_nhds hs) fun t ht => values t ht
  have time (d : ℝ) : fderiv ℝ A (s,0) (d,0) = fderiv ℝ F (s,0) (d,0) := by
    have same := DFunLike.congr_fun (alongTime.fderiv_eq (𝕜 := ℝ)) d
    change fderiv ℝ (A ∘ fun t : ℝ => (t,0)) s d = fderiv ℝ (F ∘ fun t : ℝ => (t,0)) s d at same
    rw [(dA.comp s (hasFDerivAt_prodMk_left s (0:Plane))).fderiv,
      (dF.comp s (hasFDerivAt_prodMk_left s (0:Plane))).fderiv] at same
    exact same
  have space (v : Plane) : fderiv ℝ A (s,0) (0,v) = fderiv ℝ F (s,0) (0,v) := by
    have actual := dA.comp (0:Plane) (hasFDerivAt_prodMk_right s (0:Plane))
    have avg := (((R s : V →L[ℝ] V).hasFDerivAt.comp 0 dm).const_add o)
    have same := DFunLike.congr_fun (actual.unique avg) v
    exact same.trans (columns s hs v).symm
  apply ContinuousLinearMap.ext
  intro v
  have split : v = (v.1,(0:Plane)) + ((0:ℝ),v.2) := by ext <;> simp
  conv_lhs => rw [split,map_add,time,space]
  conv_rhs => rw [split,map_add]

/-- At a nonsingular axis point the averaged chart has a smooth local inverse.
The true physical displacement F composed with that inverse fixes the physical
point and its derivative there is the identity. -/
theorem tokamak_flow_average_inverse_first_jet {J : Set ℝ} {D : Set Plane} {T : ℝ}
    (oj : IsOpen J) (od : IsOpen D) (cv : Convex ℝ J) (j₀ : 0 ∈ J) (jT : T ∈ J)
    (hT : T ≠ 0) (d₀ : (0 : Plane) ∈ D) {F : Cyl → V} (sF : ContDiffOn ℝ ∞ F (J ×ˢ D))
    (R : ℝ → V ≃L[ℝ] V) (sR : ContDiffOn ℝ ∞ (fun t => (R t : V →L[ℝ] V)) J)
    (o x : V) (orbit : ∀ t ∈ J, F (t,0)-o = R t (x-o))
    (columns : ∀ t ∈ J, ∀ v : Plane, fderiv ℝ F (t,0) (0,v) = R t (fderiv ℝ F (0,0) (0,v)))
    {t : ℝ} (ht : t ∈ J) (bij : Bijective (fderiv ℝ F (t,0))) :
    let A := tokamakFlowAverage T R o F
    let z : Cyl := (t,0)
    ∃ G : V → Cyl, G (A z) = z ∧ ContDiffAt ℝ ∞ G (A z) ∧
      (∀ᶠ q in 𝓝 z, G (A q) = q) ∧ (∀ᶠ y in 𝓝 (A z), A (G y) = y) ∧
      (F ∘ G) (A z) = A z ∧ HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ V) (A z) := by
  let A := tokamakFlowAverage T R o F
  let z : Cyl := (t,0)
  obtain ⟨_,_,_,asmooth,axis⟩ := tokamak_flow_average_first_jet oj od cv j₀ jT hT d₀ sF R sR
    o x orbit columns
  obtain ⟨center,matched⟩ := axis t ht
  let L := fderiv ℝ F z
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have nb : J ×ˢ D ∈ 𝓝 z := (oj.prod od).mem_nhds ⟨ht,d₀⟩
  have sa : ContDiffAt ℝ ∞ A z := asmooth.contDiffAt nb
  have da : HasFDerivAt A (e : Cyl →L[ℝ] V) z := by
    change HasFDerivAt A (fderiv ℝ F z) z
    rw [← matched]
    exact (sa.differentiableAt (by simp)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let G := sa.localInverse da hn
  have inv : G (A z) = z := sa.localInverse_apply_image da hn
  have strict := sa.hasStrictFDerivAt' da hn
  have df : HasFDerivAt F (e : Cyl →L[ℝ] V) (G (A z)) := by
    rw [inv]
    exact ((sF.contDiffAt nb).differentiableAt hn).hasFDerivAt
  have dg : HasFDerivAt G (e.symm : V →L[ℝ] Cyl) (A z) := strict.to_localInverse.hasFDerivAt
  refine ⟨G,inv,sa.to_localInverse da hn,strict.eventually_left_inverse,
    strict.eventually_right_inverse,(congrArg F inv).trans center.symm,?_⟩
  have idComp : (e : Cyl →L[ℝ] V).comp (e.symm : V →L[ℝ] Cyl) = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro v
    exact e.apply_symm_apply v
  simpa only [idComp] using df.comp (A z) dg

/-- The magnetic coordinate vector transported to physical space by the averaged chart. -/
def tokamakFlowReference (A : Cyl → V) (G : V → Cyl) (b : Plane → Cyl) (y : V) : V :=
  fderiv ℝ A (G y) (b (G y).2)

/-- In the genuine local inverse of the averaged chart, the reference field is
smooth and the displacement pushes it to the original magnetic field nearby. -/
theorem tokamak_flow_average_pushforward_germ {F : Cyl → V} {R : ℝ → V ≃L[ℝ] V}
    {T : ℝ} {o : V} {G : V → Cyl} {B : V → V} {b : Plane → Cyl} {z : Cyl} :
    let A := tokamakFlowAverage T R o F
    let H := F ∘ G
    let ref := tokamakFlowReference A G b
    G (A z) = z → ContDiffAt ℝ ∞ G (A z) → ContDiffAt ℝ ∞ A z →
    ContDiffAt ℝ ∞ F z → ContDiffAt ℝ ∞ b z.2 →
    (∀ᶠ q in 𝓝 z, G (A q) = q) → (∀ᶠ y in 𝓝 (A z), A (G y) = y) →
    (∀ᶠ q in 𝓝 z, fderiv ℝ F q (b q.2) = B (F q)) →
    ContDiffAt ℝ ∞ ref (A z) ∧ (B ∘ H) =ᶠ[𝓝 (A z)] fun y => fderiv ℝ H y (ref y) := by
  intro A H ref base sg sa sf sb left right mag
  have tg : Tendsto G (𝓝 (A z)) (𝓝 z) := (congrArg (fun w => Tendsto G (𝓝 (A z)) (𝓝 w)) base).mp sg.continuousAt
  have sda : ContDiffAt ℝ ∞ (fderiv ℝ A) z := sa.fderiv_right (by simp)
  have rb : ContDiffAt ℝ ∞ (fun y => b (G y).2) (A z) := by
    exact (base.symm ▸ sb).comp (A z) (contDiffAt_snd.comp (A z) sg)
  refine ⟨((base.symm ▸ sda).comp (A z) sg).clm_apply rb,?_⟩
  have nearby {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → E'} {p : E}
      (s : ContDiffAt ℝ ∞ f p) : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y :=
    ((s.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  filter_upwards [tg.eventually (nearby sa),tg.eventually (nearby sf),nearby sg,
    tg.eventually left.eventually_nhds,right,tg.eventually mag] with y da df dg inv point field
  have localid : (G ∘ A) =ᶠ[𝓝 (G y)] id := inv
  have dg' : HasFDerivAt G (fderiv ℝ G y) (A (G y)) := by
    rw [point]
    exact dg.hasFDerivAt
  have di := ((dg'.comp (G y) da.hasFDerivAt).congr_of_eventuallyEq localid.symm).unique
    (hasFDerivAt_id _)
  have action := DFunLike.congr_fun di (b (G y).2)
  change fderiv ℝ G y (fderiv ℝ A (G y) (b (G y).2)) = b (G y).2 at action
  change B (F (G y)) = fderiv ℝ (F ∘ G) y (fderiv ℝ A (G y) (b (G y).2))
  rw [(df.hasFDerivAt.comp y dg.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,action,field]

#print axioms tokamak_flow_average_first_jet
#print axioms tokamak_flow_average_inverse_first_jet
#print axioms tokamak_flow_average_pushforward_germ
end QSR.TokamakTaylor
