import QSR.Release2.front_coordinates.periodic_seam

noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.TokamakTaylor QSR.CircleElimination
open Set Filter Function Metric
open scoped Topology ContDiff Interval

def normalized (R : Plane→ℝ) (F : Cyl→V) (z : Cyl) := F (z.1*R z.2,z.2)
def lift (X : Cyl→V) (z : Cyl) := X (toIcoMod (p:=(1:ℝ)) zero_lt_one 0 z.1,z.2)

/-- All transverse and angular derivatives, including mixed ones of arbitrary order,
agree at a point of joint agreement. -/
theorem jets_of_germ {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F G : E→Y} {p : E}
    (same : F =ᶠ[𝓝 p] G) (n : ℕ) : iteratedFDeriv ℝ n F p=iteratedFDeriv ℝ n G p := by
  have close : F =ᶠ[𝓝[univ] p] G := by simpa only [nhdsWithin_univ] using same
  simpa only [iteratedFDerivWithin_univ] using close.iteratedFDerivWithin_eq (𝕜:=ℝ) same.self_of_nhds n

/-- The whole-angle normalized physical chart, with the variable period retained. -/
theorem normalized_flow_extension {Ω : Set V} {u : Field} {I : Set ℝ} {D : Set Plane}
    {F : Cyl→V} (patch : GeneratorFlowPatch Ω u I D F)
    (su : ∀ y∈Ω, ContDiffAt ℝ 1 u y) (fs : ContDiffOn ℝ ∞ F (I ×ˢ D))
    {R : Plane→ℝ} (sr : ContDiffOn ℝ ∞ R D)
    (ret : ∀ w∈D, 0<R w ∧ R w∈I ∧ F (R w,w)=F (0,w)) :
    let X := normalized R F
    let E := lift X
    (∀ w, Periodic (fun t => E (t,w)) 1) ∧ ContDiffOn ℝ ∞ E (univ ×ˢ D) ∧
    (∀ q∈Icc 0 1 ×ˢ D, E =ᶠ[𝓝 q] X ∧ ∀ n, iteratedFDeriv ℝ n E q=iteratedFDeriv ℝ n X q) ∧
    ∀ w∈D, ∀ t : ℝ, E (t,w)∈Ω ∧ HasDerivAt (fun θ => E (θ,w)) (R w • u (E (t,w))) t := by
  intro X E
  let arg := fun p : Cyl => (p.1*R p.2,p.2)
  have argAt (q : Cyl) (hq : q.2∈D) : ContDiffAt ℝ ∞ arg q :=
    (contDiffAt_fst.mul ((sr.contDiffAt (patch.labelsOpen.mem_nhds hq)).comp q contDiffAt_snd)).prodMk contDiffAt_snd
  have inside (q : Cyl) (hq : q∈Icc 0 1 ×ˢ D) : arg q∈I ×ˢ D := by
    refine ⟨patch.timeConvex.ordConnected.out patch.zeroMem (ret q.2 hq.2).2.1 ⟨mul_nonneg hq.1.1 (ret q.2 hq.2).1.le,?_⟩,hq.2⟩
    exact (mul_le_mul_of_nonneg_right hq.1.2 (ret q.2 hq.2).1.le).trans (one_mul _).le
  have smooth (q : Cyl) (hq : q∈Icc 0 1 ×ˢ D) : ContDiffAt ℝ ∞ X q :=
    (fs.contDiffAt ((patch.timeOpen.prod patch.labelsOpen).mem_nhds (inside q hq))).comp q (argAt q hq.2)
  have seam {w : Plane} (hw : w∈D) : (fun p : Cyl => X (p.1+1,p.2)) =ᶠ[𝓝 (0,w)] X := by
    have z := variable_return_seam patch su sr.continuousOn (fun v hv => (ret v hv).2.1) (fun v hv => (ret v hv).2.2) hw
    have tr : Tendsto arg (𝓝 (0,w)) (𝓝 (0,w)) := by simpa [arg] using (argAt (0,w) hw).continuousAt.tendsto
    filter_upwards [tr.eventually z] with p e
    simpa [X,normalized,arg,add_mul] using e
  obtain ⟨per,sE,germ⟩ := extend_strip zero_lt_one smooth seam
  refine ⟨per,sE,fun q hq => ⟨germ q hq,jets_of_germ (germ q hq)⟩,?_⟩
  intro w hw t
  let k := toIcoDiv (p:=(1:ℝ)) zero_lt_one 0 t
  let θ := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 t
  have basic : θ∈Ico (0:ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one t
  have hθ : (θ,w)∈Icc (0:ℝ) 1 ×ˢ D := ⟨⟨basic.1,basic.2.le⟩,hw⟩
  have xODE : HasDerivAt (fun x => X (x,w)) (R w • u (X (θ,w))) θ := by
    have fr := (fs.contDiffAt ((patch.timeOpen.prod patch.labelsOpen).mem_nhds (inside _ hθ))).differentiableAt (by simp)
    have d := fr.hasFDerivAt.comp_hasDerivAt (f:=fun x : ℝ => (x*R w,w)) θ
      (((hasDerivAt_id θ).mul_const _).prodMk (hasDerivAt_const _ _))
    rw [show ((1*R w,0):Cyl)=R w • ((1,0):Cyl) by simp,map_smul,patch.velocity _ (inside _ hθ)] at d
    exact d
  have here : E (t,w)=X (θ,w) := rfl
  refine ⟨patch.inside _ (inside _ hθ),?_⟩
  let shift := fun x : ℝ => x-k • (1:ℝ)
  have trans : Tendsto (fun x : ℝ => (shift x,w)) (𝓝 t) (𝓝 (θ,w)) := by
    exact ((continuous_id.sub continuous_const).prodMk continuous_const).continuousAt.tendsto
  have loc : (fun x : ℝ => E (x,w)) =ᶠ[𝓝 t] (fun x => X (shift x,w)) := by
    filter_upwards [trans.eventually (germ _ hθ)] with x hit
    have cancel : E (shift x,w)=E (x,w) := by
      change X (toIcoMod zero_lt_one 0 (x-k • 1),w)=X (toIcoMod zero_lt_one 0 x,w)
      rw [toIcoMod_sub_zsmul]
    exact cancel.symm.trans hit
  exact (xODE.comp_sub_const t (k • (1:ℝ))).congr_of_eventuallyEq loc

/-- Periodicity is literal for the full multilinear differential at every angle,
not only for the chart value or the angular derivative. -/
theorem lift_jets_periodic (F : Cyl→V) (w : Plane) (n : ℕ) :
    Periodic (fun t => iteratedFDeriv ℝ n (lift F) (t,w)) 1 := by
  let a : Cyl := (1,0)
  have tr : (fun q : Cyl => lift F (q+a))=lift F := by
    funext q
    simp [lift,a,toIcoMod_add_right]
  intro t
  have h := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=lift F) n a (t,w)
  rw [tr] at h
  simpa [a] using h.symm

#print axioms lift_jets_periodic
#print axioms jets_of_germ
#print axioms normalized_flow_extension
end QSR.FrontPeriodic
