import QSR.Release2.front_residuals.velocity_known
import QSR.Release2.front_coordinates.marked_descent

/-! A single cutoff radius can be chosen jointly with the Cartesian test fields. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontBox QSR.FrontVolume QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport
open Filter Function Set Metric
open scoped Topology ContDiff

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

def velocity (f : PhysicalFamily ch a o) (q : QSR.TokamakTaylor.Cyl) : ℝ :=
  (f.data (totalPressure p B y+q.2.2)).vel zero_lt_one (ψ y+q.2.1,q.1)

theorem velocity_regular (f : PhysicalFamily ch a o) : ContDiff ℝ ∞ (velocity f) ∧
    ∀ w, Periodic (fun θ => velocity f (θ,w)) 1 := by
  let Q := fun q : QSR.TokamakTaylor.Cyl => (totalPressure p B y+q.2.2,ψ y+q.2.1,q.1)
  have sQ : ContDiff ℝ ∞ Q := by dsimp [Q]; fun_prop
  exact ⟨(joint_velocity f.joint).comp sQ,fun w => ((f.data (totalPressure p B y+w.2)).vel zero_lt_one).period (ψ y+w.1)⟩

private theorem bump_pair {b h : ℝ} (bp : 0<b) (hp : 0<h) (small : 2*h≤b) (w : ℝ×ℝ) :
    tagBump b bp w*tagBump h hp w=tagBump h hp w := by
  by_cases near : w∈closedBall (0:ℝ×ℝ) b
  · rw [(tagBump b bp).one_of_mem_closedBall near,one_mul]
  · have out : b<dist w 0 := not_le.mp near
    rw [(tagBump h hp).zero_of_le_dist (small.trans out.le),mul_zero]

include ch in
private theorem image_chart (qs : StrongQS Ω B p ψ u)
    (D : PhysicalBox) (per : D.period=1) (l0 : D.l₀= -(r/2)) (l1 : D.l₁=r/2)
    (r0 : D.r₀= -(r/2)) (r1 : D.r₁=r/2)
    (agree : ∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder) {x : V} (hx : x∈D.image) :
    ∃ q : QSR.TokamakTaylor.Cyl, q.2∈ball (0:ℝ×ℝ) r ∧ periodicPosition F H q=x := by
  obtain ⟨z,m,rfl⟩ := hx
  rw [l0,l1,r0,r1,per] at m
  let q := coordOrder z
  have c : q.1∈Icc (0:ℝ) 1 := by simpa only [q,coordOrder_unpack] using Ioc_subset_Icc_self m.2.2
  have disk : q.2∈ball (0:ℝ×ℝ) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [show q= ((unpack z).2.2,(unpack z).2.1,(unpack z).1) from coordOrder_unpack _]
    obtain ⟨zl,zr,_⟩ := m
    dsimp only
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [zl.1,zl.2,zr.1,zr.2,ch.positive]
  have su (x : V) (hx : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure hx)).of_le
    (by simp : (1:WithTop ℕ∞)≤∞)
  have sr : ContDiffOn ℝ ∞ (fun w : ℝ×ℝ => H w.1) (ball 0 r) :=
    fun _ h => (ch.return_smoothAt h).contDiffWithinAt
  obtain ⟨_,_,germ,_⟩ := normalized_flow_extension ch.patch su ch.smooth sr ch.returns
  refine ⟨q,disk,(germ q ⟨c,disk⟩).1.self_of_nhds.trans ?_⟩
  exact (agree z ⟨m.1,m.2.1,Ioc_subset_Icc_self m.2.2⟩).self_of_nhds.symm

/-- For every small enough shared label cutoff, the real full-angle reconstructed
velocity descends to a smooth compact Cartesian scalar which vanishes at every
physical point on the known side, including points outside the coordinate cell. -/
theorem physical_velocity_descent (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) (α : ℝ)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (D : PhysicalBox) (per : D.period=1) (l0 : D.l₀= -(r/2)) (l1 : D.l₁=r/2)
    (r0 : D.r₀= -(r/2)) (r1 : D.r₁=r/2)
    (agree : ∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder)
    {O : Set V} (op : IsOpen O) (core : coreCircle F H⊆O) :
    ∃ d>0, ∀ h : ℝ, ∀ hp : 0<h, 2*h<d →
      ∃ g : Smooth, g.CS ∧ tsupport g.value⊆O ∩ D.image ∧
        (∀ q : QSR.TokamakTaylor.Cyl, q.2∈ball (0:ℝ×ℝ) r →
          g (periodicPosition F H q)=tagBump h hp q.2*velocity f q) ∧
        ∀ x : V, |ψ x-α| < |ψ y-α| → g x=0 := by
  obtain ⟨b,bp,_,desc⟩ := ch.descend_test_in_box dom eq qs D per l0 l1 r0 r1 agree op core
  refine ⟨min b (f.b/2),lt_min bp (half_pos f.bp),?_⟩
  intro h hp sz
  have hb := (lt_min_iff.mp sz).1
  have hf := (lt_min_iff.mp sz).2
  let v := fun q : QSR.TokamakTaylor.Cyl => tagBump h hp q.2*velocity f q
  have reg := velocity_regular f
  have sv : ContDiff ℝ ∞ v := ((tagBump h hp).contDiff.comp contDiff_snd).mul reg.1
  have pv (w : ℝ×ℝ) : Periodic (fun θ => v (θ,w)) 1 := fun t => congrArg (fun z => tagBump h hp w*z) (reg.2 w t)
  obtain ⟨g,cg,sg,gr⟩ := desc v (fun _ _ => sv.contDiffAt) pv
  have same (q : QSR.TokamakTaylor.Cyl) (hq : q.2∈ball (0:ℝ×ℝ) r) :
      g (periodicPosition F H q)=tagBump h hp q.2*velocity f q := by
    rw [gr q hq]
    change _*(_*_)=_
    rw [←mul_assoc,bump_pair bp hp hb.le]
  refine ⟨g,cg,sg,same,?_⟩
  intro x known
  by_contra nz
  have inside := (sg (subset_tsupport g.value nz)).2
  obtain ⟨q,disk,rfl⟩ := image_chart (ch:=ch) qs D per l0 l1 r0 r1 agree inside
  rw [same q disk] at nz
  have tag : tagBump h hp q.2≠0 := left_ne_zero_of_mul nz
  have near : q.2∈ball (0:ℝ×ℝ) (2*h) := by
    by_contra bad
    exact tag ((tagBump h hp).zero_of_le_dist (le_of_not_gt bad))
  have flux := congrArg Prod.fst (ch.periodic_fields dom eq qs (q:=q) disk).2.2.1
  change ψ (periodicPosition F H q)-ψ y=q.2.1 at flux
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt] at near
  have lr : totalPressure p B y+q.2.2∈around (totalPressure p B y) f.b := by
    constructor <;> linarith [near.2.1,near.2.2,f.bp]
  have sr : ψ y+q.2.1∈around (ψ y) f.b := by constructor <;> linarith [near.1.1,near.1.2,f.bp]
  have inner : |(ψ y+q.2.1)-α| < |ψ y-α| := by rwa [show ψ y+q.2.1=ψ (periodicPosition F H q) by linarith]
  exact nz (mul_eq_zero_of_right _ (physical_velocity_known f dom eq qs α covered lr sr inner q.1))

#print axioms velocity_regular
#print axioms physical_velocity_descent
end QSR.FrontVelocity
