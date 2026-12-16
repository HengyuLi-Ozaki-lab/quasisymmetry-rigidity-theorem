import FiveLift
import FiveStandard
import FiveSliceLow

/-! A common measured chart for degrees one through five. The scalar
profile and fourth mass are fixed before the fifth gauge is chosen. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {l : Fin 5 → ℝ} {c q : ℝ} {P C : ℝ → ℝ}
  {A : ℝ → Axes} {H : Physical.Z → V}

def FifthData (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (a : ℝ) (desired g : ℕ → ℝ) (X Y Z : ℝ → Jets) : Prop :=
  Trial 3 (atTime h pin) (chart5 (normalized m r) l g a desired) X Y Z ∧
  (∀ s j, j ≤ 4 → curl 3 (atTime h pin s) (X s) (Z s) j = target4 (normalized m r) l a j) ∧
  Agrees 2 (fourth h pin r) X Y Z

def FifthRows (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (a : ℝ) : Prop :=
  ∀ desired : ℕ → ℝ, ∃ (g : ℕ → ℝ) (X Y Z : ℝ → Jets),
    FifthData h pin r l a desired g X Y Z

set_option maxHeartbeats 1200000 in
theorem from_sections (h : Ready u m) (pin : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (slices : ∀ t, Moving.Slice m u p r l c q P C A H t)
    (fix : ∀ t : m.interval, Moving.Fixed B q H t.val)
    (pro : Profiles (m.params r) c q (Ψ m.x) P C)
    (y : Position ℝ m.interval 3) (z : Position ℝ m.interval 4)
    (sec : ∀ i : m.interval, SectionData Ω B u p Ψ (m.params r) l (marked r y z)
      c q (Ψ m.x) P C i i.val (A i.val) H) (e : Entry m r) (n : Normal m r) :
    ThroughFour h pin r ∧
    FifthRows h pin r (dividedForm (Pivot.orient m * Pivot.f m ^ 2) l)
      (newN3 (m.params r) c q (Ψ m.x) P C / (Pivot.orient m * Pivot.f m)^3) := by
  obtain ⟨meas,ef,ev⟩ := live_low h pin ho he hq slices pro y z sec e
  obtain ⟨v,b,o,match3⟩ := actual_cubic meas n
  refine ⟨through_four_iff.mpr ⟨v,b,o,_,_,_,_,meas,match3⟩,?_⟩
  let p0 := atTime h pin 0
  let i0 := idx h 0
  let t := readTape (sec i0) (fix i0)
  let a := newN3 (m.params r) c q (Ψ m.x) P C
  let D := dataOf (normalized m r) p0.ρ p0.f p0.δ t a
  let X := liveF h pin A H
  let Y := liveV h pin A H
  let Z := liveB h pin A H B q
  have full (s : ℝ) : Full (atTime h pin s) D (X s) (Y s) (Z s) :=
    Raw.normalized (scaled h pin r s)
      (read_raw ho he hq (sec (idx h s)) (fix (idx h s)) pro)
  have trial : Trial 3 (atTime h pin) D X Y Z := by
    refine ⟨?_,fun s k hk _ => live_diff h pin slices s k hk,
      fun s k hk _ => live_vel h pin slices s k hk⟩
    intro s
    have out := live_support (B:=B) h pin A H q s
    have f := full s
    exact ⟨live_origin h pin A H s,(ef s 1 (by decide) 0).trans (meas.left s),
      (ef s 1 (by decide) 1).trans (meas.right s),live_base h pin slices s,
      fun k _ j hj => (out k j hj).1,fun k _ j hj => (out k j hj).2.1,
      fun k _ j hj => (out k j hj).2.2,fun k _ j _ => f.field k j,
      fun j _ => f.rad j,fun j _ => f.pair j,fun j _ => f.vol j,f.rot 1⟩
  have ag := fourth_agrees meas match3
  obtain ⟨hm,hi⟩ := data_low (scaled h pin r 0) t a
  intro desired
  obtain ⟨g,U,V,G,ok,rot,lo⟩ := standardize (c:=Pivot.c m) (n3:=a/p0.δ^3)
    trial (fun _ => rfl) hm hi rfl rfl (fun _ => rfl) (fun s j _ => (full s).rot j) desired
  refine ⟨g,U,V,G,ok,rot,?_⟩
  intro s k hk j
  obtain ⟨ex,ey,ez⟩ := ag s k hk j
  obtain ⟨ix,iy,iz⟩ := lo s k hk j
  exact ⟨ex.trans ((ef s k hk j).symm.trans ix.symm),
    ey.trans ((ev s k hk j).symm.trans iy.symm),ez.trans iz.symm⟩

theorem physical_five (h : Ready u m) (pin : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r ∧ Entry m r ∧ Normal m r ∧
      ThroughFour h pin r ∧ ∃ l a, FifthRows h pin r l a := by
  obtain ⟨r,l,c,q,P,C,A,H,q2,pro,slices,fix⟩ := moving_fixed h ho he hq
  obtain ⟨x,y,z,sec⟩ := Moving.sections slices
  have bal := balance_of_disks fun s => Classical.choice ((sec s).2.disk ho he hq pro)
  have dz : ∀ s, (m.params r).D 0 s = 0 := by
    intro s
    change m.D 0 s = 0
    simpa using m.D_restrict (fun _ => (0:ℝ)) s
  obtain ⟨eq,_,_,rows⟩ := force_six bal dz m.a_ne (fun s => (m.k_pos r s).ne')
  change x = qpos m r at eq
  subst x
  have stored : m.Sections u p r :=
    ⟨c,q,Ψ m.x,P,C,H,fun i => A i.val,l,qpos m r,y,z,q2,pro,sec⟩
  obtain ⟨e,n⟩ := permanent_entry ho he hq h rows pin
  obtain ⟨t,f⟩ := from_sections h pin ho he hq slices fix pro y z (fun i => (sec i).2) e n
  exact ⟨r,stored,rows,e,n,t,_,_,f⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step
