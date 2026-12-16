import MovingForms

/-! Propagation from the initial disk on a true generator patch. The magnetic
minor is transported directly as a triple product without an inverse map. -/
noncomputable section
namespace QSR.Integration.Moving
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology
open private flow_variation pathD trace_triple const_time from QSR.TokamakFlowInvariants
open private oriented_label from Physical

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F G : Z → V}
  {c q s t : ℝ} {J : Set ℝ} {D : Set Plane} {w : Plane}

theorem minor_raw (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (patch : GeneratorFlowPatch Ω u J D G) (hw : w ∈ D) (ht : t ∈ J) :
    B (G (t,w)) ⬝ᵥ (col G Physical.X (t,w) ×₃ col G Physical.Y (t,w)) =
    B (G (0,w)) ⬝ᵥ (col G Physical.X (0,w) ×₃ col G Physical.Y (0,w)) := by
  apply const_time (f := fun j => B (G (j,w)) ⬝ᵥ
    (col G Physical.X (j,w) ×₃ col G Physical.Y (j,w))) patch.timeConvex patch.zeroMem ht
  intro j hj
  have ins := patch.inside (j,w) ⟨hj,hw⟩
  have db := (smoothAt_of_near he.smoothB (subset_closure ins)).differentiableAt (by simp)
  have bj := db.hasFDerivAt.comp_hasDerivAt j (pathD patch hw hj)
  have comm := sub_eq_zero.mp (interior_identities ho he hq ins).2.1
  have dc := flow_variation hq patch hw hj
  have dt := dotCLM.hasDerivAt_of_bilinear bj (crossCLM.hasDerivAt_of_bilinear
    (dc Physical.X) (dc Physical.Y))
  have e := trace_triple (fieldJet u (G (j,w))) (B (G (j,w)))
    (col G Physical.X (j,w)) (col G Physical.Y (j,w))
  simp only [eval_fieldJet,hq.divZero _ ins,zero_mul] at e
  rw [comm] at dt
  exact e ▸ dt

theorem flux_raw (hq : StrongQS Ω B p Ψ u) (patch : GeneratorFlowPatch Ω u J D G)
    (hw : w ∈ D) (ht : t ∈ J) : Ψ (G (t,w)) = Ψ (G (0,w)) := by
  apply const_time (f := fun j => Ψ (G (j,w))) patch.timeConvex patch.zeroMem ht
  intro j hj
  have ins := patch.inside (j,w) ⟨hj,hw⟩
  have d := (smoothAt_of_near hq.flux.smoothFlux (subset_closure ins)).differentiableAt (by simp)
  have dv := d.hasFDerivAt.comp_hasDerivAt j (pathD patch hw hj)
  rw [← eval_grad,← hq.crossEq _ ins,dot_cross_self] at dv
  exact dv

/-- For each time of interest, the chart is the generator flow with the same
normalized clock from time zero. The open transverse disk may shrink with s. -/
def FlowAt (Ω : Set V) (u : Target.Field) (c q : ℝ) (F : Z → V) (s : ℝ) : Prop :=
  ∃ (J : Set ℝ) (D : Set Plane) (G : Z → V), GeneratorFlowPatch Ω u J D G ∧
    0 ∈ D ∧ (c*q)⁻¹*s ∈ J ∧ F = G ∘ clock c q

theorem FlowAt.regular (h : FlowAt Ω u c q F s) (cn : c ≠ 0) (qp : 0 < q) :
    ∀ᶠ w : Plane in 𝓝 0, At Ω u c q F (s,w) := by
  obtain ⟨J,D,G,patch,hw,ht,rfl⟩ := h
  filter_upwards [patch.labelsOpen.mem_nhds hw] with y hy
  exact clock_at patch cn qp ⟨ht,hy⟩

theorem FlowAt.propagate (h : FlowAt Ω u c q F s) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∀ᶠ w : Plane in 𝓝 0, M F (s,w) = M F (0,w) ∧
      I B q F (s,w) = I B q F (0,w) ∧
      ∀ d, beta B q F d (s,w) = beta B q F d (0,w) := by
  obtain ⟨J,D,G,patch,hw,ht,rfl⟩ := h
  filter_upwards [patch.labelsOpen.mem_nhds hw] with y hy
  have zero : clock c q (0,y) = (0,y) := by simp [clock_apply]
  have sm := patch.regular (clock c q (s,y)) ⟨ht,hy⟩
  have sm0 := patch.regular (clock c q (0,y)) (by rw [zero]; exact ⟨patch.zeroMem,hy⟩)
  have sx : clock c q Physical.X = Physical.X := by simp [clock_apply,Physical.X]
  have sy : clock c q Physical.Y = Physical.Y := by simp [clock_apply,Physical.Y]
  have st : clock c q S = (c*q)⁻¹ • S := by simp [clock_apply,S]
  obtain ⟨mv,betaEq⟩ := strongQS_generator_flow_volume_covector ho he hq patch hy ht
  refine ⟨?_,?_,?_⟩
  · unfold M
    simp only [clock_col sm,clock_col sm0,sx,sy,st,zero]
    unfold Physical.col
    rw [map_smul,map_smul,smul_dotProduct,smul_dotProduct]
    exact congrArg (fun x : ℝ => (c*q)⁻¹ • x) mv
  · unfold I Physical.magnetic
    simp only [clock_col sm,clock_col sm0,sx,sy,Function.comp_apply,zero,smul_dotProduct]
    exact congrArg (fun x : ℝ => q⁻¹ • x) (minor_raw ho he hq patch hy ht)
  · intro d
    unfold beta
    simp only [clock_col sm,clock_col sm0,Function.comp_apply,zero]
    exact congrArg (fun x : ℝ => x/q) (betaEq (clock c q d))

theorem FlowAt.jet_equalities (h : FlowAt Ω u c q F s) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    massAt F s = massAt F 0 ∧ minorAt B q F s = minorAt B q F 0 ∧
    coeff (ray B q F s) = coeff (ray B q F 0) := by
  have ev := h.propagate ho he hq
  refine ⟨Taylor.congr (ev.mono fun _ h => h.1),Taylor.congr (ev.mono fun _ h => h.2.1),
    Taylor.congr ?_⟩
  filter_upwards [ev] with w hw
  unfold ray
  rw [hw.2.2,hw.2.2]

theorem FlowAt.flux_disk (h : FlowAt Ω u c q F s) (hq : StrongQS Ω B p Ψ u)
    {a b e : ℝ} (lab : (fun z => flux Ψ c q e F (0,z)) =ᶠ[𝓝 (0:Plane)]
      fun z => morse a b (0,z)) :
    ∀ᶠ z : Plane in 𝓝 0, flux Ψ c q e F =ᶠ[𝓝 (s,z)] morse a b := by
  obtain ⟨J,D,G,patch,hw,ht,rfl⟩ := h
  have ct : Continuous (fun z : Plane => (s,z)) := continuous_const.prodMk continuous_id
  have loc : flux Ψ c q e (G ∘ clock c q) =ᶠ[𝓝 (s,(0:Plane))] morse a b := by
    have cl : Tendsto Prod.snd (𝓝 (s,(0:Plane))) (𝓝 (0:Plane)) := continuous_snd.tendsto _
    have time : Tendsto (fun x : Z => (c*q)⁻¹*x.1)
        (𝓝 (s,(0:Plane))) (𝓝 ((c*q)⁻¹*s)) := (continuous_const.mul continuous_fst).tendsto _
    filter_upwards [cl.eventually lab,cl.eventually (show ∀ᶠ w in 𝓝 (0:Plane), w ∈ D from patch.labelsOpen.mem_nhds hw),
      time.eventually (show ∀ᶠ t in 𝓝 ((c*q)⁻¹*s), t ∈ J from patch.timeOpen.mem_nhds ht)] with z hz hd hj
    have f : Ψ (G (clock c q z)) = Ψ (G (clock c q (0,z.2))) := by
      rw [clock_apply,clock_apply,mul_zero]
      exact flux_raw hq patch hd hj
    change flux Ψ c q e (G ∘ clock c q) z = morse a b (0,z.2)
    rw [← hz]
    unfold flux
    simp only [Function.comp_apply,f]
  exact (ct.tendsto 0).eventually (eventually_eventually_nhds.mpr loc)

theorem FlowAt.profiles (h : FlowAt Ω u c q F s) (hq : StrongQS Ω B p Ψ u)
    (cn : c ≠ 0) (qp : 0 < q) {P C : ℝ → ℝ}
    (pm : ∀ y ∈ closure Ω, p y = P (Ψ y))
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 (F (s,0))] C ∘ Ψ)
    (sp : ∀ᶠ t in 𝓝 (Ψ (F (s,0))), ContDiffAt ℝ ∞ P t)
    (sc : ∀ᶠ t in 𝓝 (Ψ (F (s,0))), ContDiffAt ℝ ∞ C t) :
    ∀ᶠ z : Plane in 𝓝 0, p =ᶠ[𝓝[Ω] F (s,z)] P ∘ Ψ ∧
      (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F (s,z)] C ∘ Ψ ∧
      ContDiffAt ℝ 1 P (Ψ (F (s,z))) ∧ ContDiffAt ℝ 1 C (Ψ (F (s,z))) := by
  have at0 := (h.regular cn qp).self_of_nhds
  have ct : Tendsto (fun z : Plane => F (s,z)) (𝓝 0) (𝓝 (F (s,0))) :=
    at0.smooth.continuousAt.tendsto.comp ((continuous_const.prodMk continuous_id).tendsto _)
  have ft := (smoothAt_of_near hq.flux.smoothFlux (subset_closure at0.inside)).continuousAt.tendsto.comp ct
  filter_upwards [ct.eventually (eventually_eventually_nhds.mpr cm),ft.eventually sp,ft.eventually sc]
    with z hc hp hg
  refine ⟨?_,hc.filter_mono nhdsWithin_le_nhds,hp.of_le (by simp),hg.of_le (by simp)⟩
  filter_upwards [self_mem_nhdsWithin] with y hy using pm y (subset_closure hy)

theorem center_masses (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    {K lam ε : ℝ} (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (at0 : At Ω u c q F (0,0)) (crit : grad Ψ (F (0,0)) = 0)
    (ex : Physical.col F Physical.X (0,0) = label B (F (0,0)) 1 0)
    (ey : Physical.col F Physical.Y (0,0) = label B (F (0,0)) 0 1) :
    massAt F 0 0 0 = 1 ∧ minorAt B q F 0 0 0 = 1 := by
  have mi := (at0.axis_source he ax crit).2.1
  have iv : I B q F (0,0) = 1 := by
    unfold I Physical.magnetic
    rw [ex,ey]
    exact oriented_label ho he hq ax at0.inside crit
  unfold massAt minorAt
  rw [Taylor.origin,Taylor.origin,mi,iv]
  exact ⟨rfl,rfl⟩

end QSR.Integration.Moving

namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {m : Mark Ω B Ψ} {c q K lam ε : ℝ} {P C : ℝ → ℝ} {F : Z → V}

/-- The only radial and Morse conditions are on the initial disk. -/
structure Moving.Initial (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar)
    (K c q : ℝ) (P C : ℝ → ℝ) (F : Z → V) : Prop where
  pressure : ∀ y ∈ closure Ω, p y = P (Ψ y)
  pair : ∀ i : m.interval, (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 (F (i.val,0))] C ∘ Ψ
  sp : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t
  sc : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t
  center : ∀ i : m.interval, F (i.val,0) = m.path i.val
  smooth : ∀ i : m.interval, Moving.Germ F i.val
  flow : ∀ i : m.interval, Moving.FlowAt Ω u c q F i.val
  xCol : ∀ i : m.interval, Physical.col F Physical.X (i.val,0) = label B (m.path i.val) 1 0
  yCol : ∀ i : m.interval, Physical.col F Physical.Y (i.val,0) = label B (m.path i.val) 0 1
  labels : (fun z => flux Ψ c q (Ψ m.x) F (0,z)) =ᶠ[𝓝 (0:Plane)] fun z => morse m.a m.b (0,z)
  mx : Moving.massAt F 0 1 0 = -1
  my : Moving.massAt F 0 1 1 = 0
  ix : Moving.minorAt B q F 0 1 0 = 1
  iy : Moving.minorAt B q F 0 1 1 = 0
  gauge : Agree 4 (coeff (ray B q F 0)) (Moving.rawRadial
    (m.params (measured Moving.blank K c q (Ψ m.x) P C))
    (Moving.massAt F 0) (Moving.minorAt B q F 0))

theorem Moving.Initial.propagate (ini : Moving.Initial m u p K c q P C F)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) :
    m.FormsSections u p K c q := by
  let j : m.interval := ⟨0,by simpa [Mark.interval] using m.arc.origin⟩
  have at0 := ((ini.flow j).regular ax.ratio ax.speed).self_of_nhds
  have ct : grad Ψ (F (j.val,0)) = 0 := by
    rw [ini.center j]
    exact (Moving.point m j.property).2.1
  have ex := ini.xCol j
  have ey := ini.yCol j
  rw [← ini.center j] at ex ey
  obtain ⟨mv,iv⟩ := Moving.center_masses ho he hq ax at0 ct ex ey
  refine ⟨P,C,F,ini.pressure,ini.sp,ini.sc,⟨mv,iv,ini.mx,ini.ix,ini.my,ini.iy⟩,?_⟩
  intro i
  have f := ini.flow i
  obtain ⟨hm,hi,hr⟩ := f.jet_equalities ho he hq
  have same : Ψ (F (i.val,0)) = Ψ m.x := by
    rw [ini.center i]
    obtain ⟨ins,cr,_⟩ := Moving.point m i.property
    obtain ⟨ins0,cr0,_⟩ := m.arc.points 0 m.arc.origin
    rw [m.arc.mark] at ins0 cr0
    exact QSR.EndpointProfile.flux_axis_value_constant hq.flux (subset_closure ins)
      (subset_closure ins0) cr cr0
  refine ⟨ini.center i,ini.smooth i,f.regular ax.ratio ax.speed,ini.xCol i,ini.yCol i,
    f.flux_disk hq ini.labels,f.profiles hq ax.ratio ax.speed ini.pressure (ini.pair i)
      (by rw [same]; exact ini.sp) (by rw [same]; exact ini.sc),?_,?_,?_⟩
  · rw [hm]; exact Agree.refl _ _
  · rw [hi]; exact Agree.refl _ _
  · rw [hr]; exact ini.gauge

def FlowLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ (m : Mark Ω B Ψ) (P C : ℝ → ℝ) (F : Z → V),
      Ready u m ∧ Moving.Initial m u p K c q P C F

theorem formsLift_of_flow (h : FlowLift) : FormsLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨m,P,C,F,ready,ini⟩ := h Ω B p Ψ u ho he hq c q K lam ε ax hit
  exact ⟨m,ready,Moving.Initial.propagate ini ho he hq ax⟩

theorem measuredLift_of_flow (h : FlowLift) : MeasuredLift :=
  measuredLift_of_forms (formsLift_of_flow h)

#print axioms Moving.minor_raw
#print axioms Moving.flux_raw
#print axioms Moving.FlowAt.regular
#print axioms Moving.FlowAt.propagate
#print axioms Moving.FlowAt.jet_equalities
#print axioms Moving.FlowAt.flux_disk
#print axioms Moving.FlowAt.profiles
#print axioms Moving.center_masses
#print axioms Moving.Initial.propagate
#print axioms formsLift_of_flow
#print axioms measuredLift_of_flow

end QSR.Integration
