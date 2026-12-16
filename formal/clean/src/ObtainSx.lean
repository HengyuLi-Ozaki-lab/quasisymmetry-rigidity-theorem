import LiveSx
import Assembly28

/-! Keep all five measured orders in the original Frenet frame at the
original mark. No permanent case and no reparametrisation are assumed. -/
noncomputable section
namespace QSR.Integration.LiveSx
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor Ord.Lead.Perm.Body Ord.AxisField
open QSR.Source
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {l : Fin 5 → ℝ} {c q : ℝ} {P C : ℝ → ℝ}
  {A : ℝ → Axes} {H : Physical.Z → V}
set_option maxHeartbeats 5000000
set_option maxRecDepth 52000

theorem measured (h : Ready u m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (slices : ∀ s, Moving.Slice m u p r l c q P C A H s)
    (fix : ∀ t : m.interval, Moving.Fixed B q H t.val)
    (pro : Profiles (m.params r) c q (Ψ m.x) P C)
    {x : Position ℝ m.interval 2} {y : Position ℝ m.interval 3} {z : Position ℝ m.interval 4}
    (sec : ∀ s : m.interval, SectionData Ω B u p Ψ (m.params r) l
      (immersion (m.params r) x y z) c q (Ψ m.x) P C s s.val (A s.val) H) :
    Measured m r := by
  let t := Step.readTape (sec (idx h 0)) (fix (idx h 0))
  let F := fun s : m.interval => vecCoeff (disp (A s.val) H s.val)
  let V := fun s : m.interval => vecCoeff (Physical.vel (A s.val) H s.val)
  let Z := fun s : m.interval => vecCoeff (Physical.mag (A s.val) B q H s.val)
  refine ⟨l,t,newN3 (m.params r) c q (Ψ m.x) P C,F,V,Z,?_,?_,?_,?_,?_,?_,?_,
    fun _ _ _ hj => vec_support _ hj,fun _ _ _ hj => vec_support _ hj,
    fun _ _ _ hj => vec_support _ hj⟩
  · intro s
    exact Step.read_raw ho he hq (sec s) (fix s) pro
  · change Agree 4 (coeff (ray B q H 0)) _
    rw [← (fix (idx h 0)).sameRay]
    exact (sec _).gauge
  · intro s j
    exact (sec s).position 0 (by decide) j
  · intro s
    exact (sec s).position 1 (by decide) 0
  · intro s
    exact (sec s).position 1 (by decide) 1
  · intro s
    exact (slices s).full_velocity
  · intro s n j _ hn _
    obtain ⟨g,hg⟩ := (sec s).liveDisk ho he hq pro
    have hz := g.curlEq n hn j
    rw [hg] at hz
    change conv dot (dX (Z s)) (dY (F s)) n j-conv dot (dY (Z s)) (dX (F s)) n j = _
    rw [Agree.product dot (Agree.refl 3 (dX (Z s))) (sec s).position.dy n hn j,
      Agree.product dot (Agree.refl 3 (dY (Z s))) (sec s).position.dx n hn j]
    exact hz

theorem obtain_rows (h : Ready u m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ FieldRows h r ∧ Measured m r := by
  obtain ⟨r,l,c,q,P,C,A,H,q2,pro,slices,fix⟩ := moving_fixed h ho he hq
  obtain ⟨x,y,z,sec⟩ := Moving.sections slices
  have stored : m.Sections u p r :=
    ⟨c,q,Ψ m.x,P,C,H,fun i => A i.val,l,x,y,z,q2,pro,sec⟩
  exact ⟨r,stored,(rows_iff_field h r).mp (m.rows_of_sections ho he hq stored),
    measured h ho he hq slices fix pro (fun i => (sec i).2)⟩

end QSR.Integration.LiveSx
