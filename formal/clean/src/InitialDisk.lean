import FlowAssembly

/-! Propagate the two physical columns using first variations of the two
magnetic observations and the preserved covector. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.VacuumRank Set Filter Matrix
open scoped ContDiff Topology
open private recover_label from Physical

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F : Z → V}
  {c q s l n a b K lam ε : ℝ} {P C : ℝ → ℝ} {m : Mark Ω B Ψ}

namespace Moving

theorem FlowAt.observations (h : FlowAt Ω u c q F s)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    (fun w => (strength B (F (s,w)),alongB B (F (s,w)))) =ᶠ[𝓝 (0:Plane)]
      fun w => (strength B (F (0,w)),alongB B (F (0,w))) := by
  obtain ⟨J,D,G,patch,hw,ht,rfl⟩ := h
  filter_upwards [patch.labelsOpen.mem_nhds hw] with y hy
  obtain ⟨h₁,h₂,_⟩ := strongQS_generator_flow_observations ho he hq patch ht hy
  simpa only [Function.comp_apply, clock_apply, mul_zero] using Prod.ext h₁ h₂

theorem FlowAt.columns (h : FlowAt Ω u c q F s) (z : FlowAt Ω u c q F 0)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (cn : c ≠ 0) (qp : 0 < q) (fr : FirstFrame Ω B u Ψ (q^2) a b)
    (zh : grad Ψ (F (0,0)) = 0) (sh : grad Ψ (F (s,0)) = 0)
    (d : Plane) (init : col F (0,d) (0,0) = label B (F (0,0)) l n) :
    col F (0,d) (s,0) = label B (F (s,0)) l n := by
  have at₀ := (z.regular cn qp).self_of_nhds
  have atₛ := (h.regular cn qp).self_of_nhds
  let D := fun t : ℝ => (fderiv ℝ (strength B) (F (t,0))).prod
    (fderiv ℝ (alongB B) (F (t,0)))
  let L := ContinuousLinearMap.inr ℝ ℝ Plane
  have dif (t : ℝ) (ft : At Ω u c q F (t,0)) :
      HasFDerivAt (fun w => (strength B (F (t,w)),alongB B (F (t,w))))
        ((D t).comp ((fderiv ℝ F (t,0)).comp L)) 0 := by
    have rg := data_smooth (smoothAt_of_near he.smoothB (subset_closure ft.inside))
    have df := (ft.smooth.differentiableAt (by norm_num)).hasFDerivAt
    have pl : HasFDerivAt (fun w : Plane => (t,w)) L 0 :=
      (hasFDerivAt_const (𝕜:=ℝ) t (0:Plane)).prodMk (hasFDerivAt_id _)
    exact (((rg.1.differentiableAt (by simp)).hasFDerivAt.prodMk
      (rg.2.1.differentiableAt (by simp)).hasFDerivAt).comp (t,0) df).comp 0 pl
  have key := DFunLike.congr_fun ((dif s atₛ).unique
      ((dif 0 at₀).congr_of_eventuallyEq (h.observations ho he hq))) d
  change D s (col F (0,d) (s,0)) = D 0 (col F (0,d) (0,0)) at key
  rw [init] at key
  obtain ⟨r₁,r₂,_⟩ := fr.rows _ (subset_closure at₀.inside) zh l n
  rw [div_eq_iff (by positivity : 2*q^2 ≠ 0)] at r₁
  rw [Real.sqrt_sq qp.le,div_eq_iff (by positivity : 2*q^2*q ≠ 0)] at r₂
  apply recover_label ho he hq fr atₛ.inside sh qp _ l n
  · have bh := (h.propagate ho he hq).self_of_nhds.2.2 (0,d)
    unfold beta at bh
    rw [init] at bh
    have bg : B (F (0,0)) ⬝ᵥ grad (strength B) (F (0,0)) = 0 :=
      (eval_grad _ _ _).trans (QSR.GermFlux.axis_observations ho he hq at₀.inside zh).1
    rw [(div_left_inj' qp.ne').mp bh]
    simp only [label,dotProduct_smul,dotProduct_add,dot_self_cross,bg,smul_zero,add_zero]
  · exact (congrArg Prod.fst key).trans (r₁.trans (mul_comm _ _))
  · exact (congrArg Prod.snd key).trans (r₂.trans (mul_comm _ _))

end Moving

structure Moving.Disk (m : Mark Ω B Ψ) (u : Target.Field) (p : Scalar)
    (K c q : ℝ) (P C : ℝ → ℝ) (F : Z → V) : Prop where
  pressure : ∀ y ∈ closure Ω, p y = P (Ψ y)
  pair : ∀ i : m.interval, (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝 (F (i.val,0))] C ∘ Ψ
  sp : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ P t
  sc : ∀ᶠ t in 𝓝 (Ψ m.x), ContDiffAt ℝ ∞ C t
  center : ∀ i : m.interval, F (i.val,0) = m.path i.val
  smooth : ∀ i : m.interval, Moving.Germ F i.val
  flow : ∀ i : m.interval, Moving.FlowAt Ω u c q F i.val
  xCol : Physical.col F Physical.X (0,0) = label B (F (0,0)) 1 0
  yCol : Physical.col F Physical.Y (0,0) = label B (F (0,0)) 0 1
  labels : (fun z => flux Ψ c q (Ψ m.x) F (0,z)) =ᶠ[𝓝 (0:Plane)] fun z => morse m.a m.b (0,z)
  mx : Moving.massAt F 0 1 0 = -1
  my : Moving.massAt F 0 1 1 = 0
  ix : Moving.minorAt B q F 0 1 0 = 1
  iy : Moving.minorAt B q F 0 1 1 = 0
  gauge : Agree 4 (coeff (ray B q F 0)) (Moving.rawRadial
    (m.params (measured Moving.blank K c q (Ψ m.x) P C))
    (Moving.massAt F 0) (Moving.minorAt B q F 0))

def DiskLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ (m : Mark Ω B Ψ) (P C : ℝ → ℝ) (F : Z → V),
      Ready u m ∧ Moving.Disk m u p K c q P C F

theorem Moving.Disk.initial (ini : Moving.Disk m u p K c q P C F)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε) (ready : Ready u m) :
    Moving.Initial m u p K c q P C F := by
  let j : m.interval := ⟨0,by simpa [Mark.interval] using m.arc.origin⟩
  have z : FlowAt Ω u c q F 0 := ini.flow j
  have crit (i : m.interval) : grad Ψ (F (i.val,0)) = 0 := by
    rw [ini.center i]
    exact (point m i.property).2.1
  obtain ⟨ins,hz,_⟩ := point m j.property
  have fr := ready.calibrated
  rw [(ax.matches m.laws (subset_closure ins) hz).1] at fr
  refine ⟨ini.pressure,ini.pair,ini.sp,ini.sc,ini.center,ini.smooth,ini.flow,?_,?_,
    ini.labels,ini.mx,ini.my,ini.ix,ini.iy,ini.gauge⟩
  · intro i
    rw [← ini.center i]
    exact (ini.flow i).columns z ho he hq ax.ratio ax.speed fr (crit j) (crit i) (1,0) ini.xCol
  · intro i
    rw [← ini.center i]
    exact (ini.flow i).columns z ho he hq ax.ratio ax.speed fr (crit j) (crit i) (0,1) ini.yCol

theorem flowLift_of_disk (disk : DiskLift) : FlowLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax nonempty
  obtain ⟨m,P,C,F,ready,ini⟩ := disk Ω B p Ψ u ho he hq c q K lam ε ax nonempty
  exact ⟨m,P,C,F,ready,ini.initial ho he hq ax ready⟩

theorem conjectureA_of_disk {model : Ord.Model} (disk : DiskLift)
    (rows : Ord.ScalarRep model) (closed : Ord.NoOrbit model)
    (eliminate : PinneyProjection) (collar : QSR.Slice.SliceInput) :
    QSR.Target.ConjectureA :=
  conjectureA_of_flow (flowLift_of_disk disk) rows closed eliminate collar

end QSR.Integration
