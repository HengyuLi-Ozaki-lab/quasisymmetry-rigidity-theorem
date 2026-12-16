import QSR.Release2.front_coordinates.periodic_assembly

/-! Actual instances of the frozen flux/angle transport Chart on one uniform open rectangle. -/
noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.ProjectedTransport QSR.TransverseFlux QSR.FrontCoordinates QSR.TokamakTaylor
open Matrix Set Filter Function Metric
open scoped Topology ContDiff

private theorem clamp_half {ε : ℝ} (h : 0<ε) (v : ℝ) :
    Nonempty (Clamp (Ioo (v-ε/2) (v+ε/2)) (Ioo (v-ε) (v+ε))) := by
  have sub : Icc (v-ε/2) (v+ε/2)⊆Ioo (v-ε) (v+ε) := fun z hz =>
    ⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨c⟩ := exists_clamp isCompact_Icc isOpen_Ioo (convex_Ioo ..) sub
    (show (Ioo (v-ε) (v+ε)).Nonempty from ⟨v,by constructor <;> linarith⟩)
  exact ⟨c.val,c.smooth,c.inside,fun z hz => c.germ z (Ioo_subset_Icc_self hz)⟩

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V}

/-- The global extensions of one physical family are jointly smooth in all variables. -/
structure JointData (d : ℝ→Data 1) : Prop where
  a : ContDiff ℝ ∞ (uncurry fun l => (d l).a)
  C : ContDiff ℝ ∞ (uncurry fun l => (d l).C)
  b : ContDiff ℝ ∞ (uncurry fun l => (d l).b)
  delta : Joint (fun l => (d l).delta.val)
  s : Joint (fun l => (d l).s.val)
  innerU : Joint (fun l => (d l).innerU.val)
  transverseU : Joint (fun l => (d l).transverseU.val)

/-- For one and the same actual chart, produce all frozen transport data and actual
Chart values on a nonzero common interval of absolute total pressures and absolute fluxes. -/
theorem actual_transport_family (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (a o : V) :
    ∃ (P : ℝ→ℝ), (∀ x∈closure Ω, p x=P (ψ x)) ∧ ∃ ε>0, ∃ d : ℝ→Data 1,
    JointData d ∧ ∀ l∈Ioo (totalPressure p B y-ε) (totalPressure p B y+ε),
    ∃ c : Chart (d l) (Ioo (ψ y-ε) (ψ y+ε)) Ω B u p ψ P a o,
      c.x=pressureSlice F H (ψ y) (l-totalPressure p B y) ∧ c.label=l ∧
      (∀ s, c.g s=sectionSpeed F B (s-ψ y,l-totalPressure p B y)) ∧
      ∀ s∈Ioo (ψ y-ε) (ψ y+ε), let w := (s-ψ y,l-totalPressure p B y)
        (d l).a s=angularCoefficient F H B p w ∧ (d l).C s=sectionPairing F B u w ∧
        (d l).b s=(l-2*P s)*(H w.1)⁻¹/(-(angularCoefficient F H B p w*sectionSpeed F B w)) := by
  obtain ⟨P,press,sys⟩ := original_profile_system dom eq qs
  obtain ⟨ε,ep,small,δ,dp,sa0,nonzero⟩ := ch.nonzero_coefficient_band dom eq qs
  let l₀ := totalPressure p B y
  let r₀ := ψ y
  let I := Ioo (l₀-ε) (l₀+ε)
  let D := Ioo (r₀-ε) (r₀+ε)
  let I' := Ioo (l₀-ε/2) (l₀+ε/2)
  let D' := Ioo (r₀-ε/2) (r₀+ε/2)
  let v := fun z : ℝ×ℝ => (z.2-r₀,z.1-l₀)
  have sv : ContDiff ℝ ∞ v := (contDiff_snd.sub contDiff_const).prodMk (contDiff_fst.sub contDiff_const)
  have small' : ε<r := by linarith
  have sm {z} (h : z∈I ×ˢ D) : v z∈ball 0 ε := centered_open_rectangle h
  have inside {z} (h : z∈I ×ˢ D) : v z∈ball 0 r := ball_subset_ball small'.le (sm h)
  let E := periodicPosition F H
  have smoothE (q : QSR.TokamakTaylor.Cyl) (hq : q.2∈ball 0 r) :=
    ch.periodic_fields dom eq qs (q:=q) hq
  let sam : Sampling I D Ω := {
    E,r₀,l₀
    smooth := fun z hz => (smoothE _ (inside (z:=(z.1,z.2.1)) hz)).2.1
    inside := fun z hz => (smoothE _ (inside (z:=(z.1,z.2.1)) hz)).1
    per := fun z _ t => by simp [E,periodicPosition,lift,toIcoMod_add_right] }
  let a₀ := angularCoefficient F H B p ∘ v
  let c₀ := sectionPairing F B u ∘ v
  let g₀ := sectionSpeed F B ∘ v
  let ν := fun z => (H (v z).1)⁻¹
  let p₀ := fun z => p (F (0,v z))
  let b₀ := fun z : ℝ×ℝ => (z.1-2*p₀ z)*ν z/(-(a₀ z*g₀ z))
  have sa z (hz : z∈I ×ˢ D) : ContDiffAt ℝ ∞ a₀ z :=
    (sa0.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith : ε≤2*ε) (sm hz)))).comp z sv.contDiffAt
  have sc z (hz : z∈I ×ˢ D) : ContDiffAt ℝ ∞ c₀ z :=
    ((ch.section_data_smooth eq qs).2.contDiffAt (isOpen_ball.mem_nhds (inside hz))).comp z sv.contDiffAt
  have sg z (hz : z∈I ×ˢ D) : ContDiffAt ℝ ∞ g₀ z :=
    ((ch.section_data_smooth eq qs).1.contDiffAt (isOpen_ball.mem_nhds (inside hz))).comp z sv.contDiffAt
  have na z (hz : z∈I ×ˢ D) : a₀ z≠0 :=
    abs_pos.mp (dp.trans_le (nonzero _ (ball_subset_closedBall (sm hz))).1)
  have ng z (hz : z∈I ×ˢ D) : g₀ z≠0 :=
    abs_pos.mp (dp.trans_le (nonzero _ (ball_subset_closedBall (sm hz))).2)
  have base (z) (hz : z∈I ×ˢ D) := ch.base_mem (inside hz)
  have sp z (hz : z∈I ×ˢ D) : ContDiffAt ℝ ∞ p₀ z :=
    (smoothAt_of_near eq.smoothP (subset_closure (ch.patch.inside _ (base z hz)))).comp z
      ((ch.smooth.contDiffAt ((ch.patch.timeOpen.prod isOpen_ball).mem_nhds (base z hz))).comp z
        (contDiffAt_const.prodMk sv.contDiffAt))
  have np z (hz : z∈I ×ˢ D) : p₀ z=P z.2 := by
    have f := congrArg Prod.fst (ch.labels _ (base z hz))
    change ψ (F (0,v z))-r₀=z.2-r₀ at f
    exact (press _ (subset_closure (ch.patch.inside _ (base z hz)))).trans (congrArg P (sub_left_inj.mp f))
  have sb z (hz : z∈I ×ˢ D) : ContDiffAt ℝ ∞ b₀ z := by
    have sn : ContDiffAt ℝ ∞ ν z := ((ch.return_smoothAt (inside hz)).comp z sv.contDiffAt).inv
      (ch.returns _ (inside hz)).1.ne'
    exact ((contDiffAt_fst.sub (contDiffAt_const.mul (sp z hz))).mul sn).div
      (((sa z hz).mul (sg z hz)).neg) (neg_ne_zero.mpr (mul_ne_zero (na z hz) (ng z hz)))
  let coef : TransportCoeffs I D := ⟨a₀,c₀,g₀,b₀,ν,sa,sc,sg,sb,na,ng⟩
  obtain ⟨cb⟩ := clamp_half ep l₀
  obtain ⟨cr⟩ := clamp_half ep r₀
  let dat := transportData cb cr coef eq qs a o sam
  let raw := physical_data eq qs a o sam coef.b coef.g coef.sb coef.sg coef.nonG
  have joint : JointData dat := ⟨cb.scalar_smooth cr sa,cb.scalar_smooth cr sc,cb.scalar_smooth cr sb,
    cb.extendRow_joint cr raw.delta,cb.extendRow_joint cr raw.s,cb.extendRow_joint cr raw.innerU,cb.extendRow_joint cr raw.transverseU⟩
  refine ⟨P,press,ε/2,half_pos ep,dat,joint,fun l hl => ?_⟩
  have ol : l∈I := by
    change l₀-ε/2<l ∧ l<l₀+ε/2 at hl
    exact ⟨by linarith [hl.1],by linarith [hl.2]⟩
  let chart := assemble eq qs sys a o cb cr sam coef isOpen_Ioo hl (fun q hq => by
    have h : (l,q.1)∈I ×ˢ D := ⟨ol,hq⟩
    have physical := ch.pressure_slice_coefficients dom eq qs (q:=q) (inside h) (ng _ h)
    obtain ⟨_,_,flux,pressure,speed,dot,gen,trans⟩ := physical
    refine ⟨flux,?_,speed,dot,gen,⟨_,trans⟩,?_⟩
    · simpa [l₀] using pressure
    · change -(a₀ (l,q.1)*g₀ (l,q.1))*((l-2*p₀ (l,q.1))*ν (l,q.1)/(-(a₀ (l,q.1)*g₀ (l,q.1))))=_
      rw [np _ h,←mul_div_assoc,mul_div_cancel_left₀ _ (neg_ne_zero.mpr (mul_ne_zero (na _ h) (ng _ h)))])
  refine ⟨chart,rfl,rfl,fun _ => rfl,fun s hs => ?_⟩
  have dr : s∈D := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have left : cb.val l=l := (cb.germ l hl).self_of_nhds
  have right : cr.val s=s := (cr.germ s hs).self_of_nhds
  change a₀ (cb.val l,cr.val s)=_ ∧ c₀ (cb.val l,cr.val s)=_ ∧ b₀ (cb.val l,cr.val s)=_
  rw [left,right]
  refine ⟨rfl,rfl,?_⟩
  simp only [b₀,np (l,s) ⟨ol,dr⟩]
  rfl

/-- For one and the same actual chart, produce all frozen transport data and actual
Chart values on a nonzero common interval of absolute total pressures and absolute fluxes. -/
theorem actual_transport_charts (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (a o : V) :
    ∃ (P : ℝ→ℝ), (∀ x∈closure Ω, p x=P (ψ x)) ∧ ∃ ε>0, ∃ d : ℝ→Data 1,
    ∀ l∈Ioo (totalPressure p B y-ε) (totalPressure p B y+ε),
    ∃ c : Chart (d l) (Ioo (ψ y-ε) (ψ y+ε)) Ω B u p ψ P a o,
      c.x=pressureSlice F H (ψ y) (l-totalPressure p B y) ∧ c.label=l ∧
      ∀ s, c.g s=sectionSpeed F B (s-ψ y,l-totalPressure p B y) := by
  obtain ⟨P,e,ε,pos,d,_,rest⟩ := actual_transport_family ch dom eq qs a o
  refine ⟨P,e,ε,pos,d,fun l hl => ?_⟩
  obtain ⟨c,x,label,g,_⟩ := rest l hl
  exact ⟨c,x,label,g⟩

#print axioms actual_transport_family
#print axioms actual_transport_charts
end QSR.FrontPeriodic
