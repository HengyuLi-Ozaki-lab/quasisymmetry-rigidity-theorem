import FiveSliceArc

/-! The low-order comparison uses the actual magnetic coefficients.
A generic choice from Nonempty would not identify its magnetic series
with that of the transported disk. -/
noncomputable section
namespace QSR.Physical
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open private sm_eq from Slices

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}
  {ι : Type*} {d : Params ℝ ι} {m : Fin 5 → ℝ} {H : ι → Series (Vec ℝ)}
  {c q e s : ℝ} {F : Z → V} {P C : ℝ → ℝ} {i : ι} {A : Axes}

theorem SectionData.liveDisk (g : SectionData Ω B u p Ψ d m H c q e P C i s A F)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (r : Profiles d c q e P C) : ∃ a : Disk d m H i, a.B = mag A B q F s := by
  obtain ⟨sp,sv,sb⟩ := smooth_disk A he g.regular
  have area := (sp.D (1,0)).cross (sp.D (0,1))
  obtain ⟨vm,vi⟩ := g.determinants
  obtain ⟨sc,wc,sdc,wdc⟩ := profileC d r.cs r.c0 r.c1 r.c2
  obtain ⟨sdp,wdp⟩ := profileP d r.ps r.p1 r.p2
  obtain ⟨betaS,rot⟩ := g.pairCurl ho he hq
  exact ⟨⟨disp A F s,vel A F s,mag A B q F s,fun z => M F (s,z),fun z => I B q F (s,z),
    pairing C c q e ∘ quad d.a d.b,ray B q F s,
    deriv (pressure P c q e) ∘ quad d.a d.b,deriv (pairing C c q e) ∘ quad d.a d.b,
    sp,sv,sb,sm_eq (sv.dot area) vm,sm_eq (sb.dot area) vi,sc,sm_eq (sb.dot sp.Euler) g.radial,
    sdp,sdc,g.position,g.velocity,g.massJet,g.fluxJet,wc,g.gauge,wdp,wdc,
    g.magneticEq hq,g.radial,betaS,vm,(curl_disk A he g.regular).trans rot⟩,rfl⟩

end QSR.Physical

namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor (Agree vecCoeff balance_of_disks)

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {l : Fin 5 → ℝ} {c q : ℝ} {P C : ℝ → ℝ}
  {A : ℝ → Axes} {H : Physical.Z → V}

theorem live_low (h : Ready u m) (pin : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (slices : ∀ t, Moving.Slice m u p r l c q P C A H t)
    (pro : Profiles (m.params r) c q (Ψ m.x) P C)
    (y : Position ℝ m.interval 3) (z : Position ℝ m.interval 4)
    (sec : ∀ i : m.interval, SectionData Ω B u p Ψ (m.params r) l (marked r y z)
      c q (Ψ m.x) P C i i.val (A i.val) H) (e : Entry m r) :
    Measured h pin r (dividedForm (Pivot.orient m * Pivot.f m ^ 2) l)
      (place h pin r y z) (speed h pin r y z) (liveB h pin A H B q) ∧
    (∀ s, Agree 4 (liveF h pin A H s) (place h pin r y z s)) ∧
    (∀ s, Agree 4 (liveV h pin A H s) (speed h pin r y z s)) := by
  choose a ha using fun t => (sec t).liveDisk ho he hq pro
  have bal := balance_of_disks a
  have df := lower_of_slices h pin (marked r y z) slices (fun i => (sec i).position)
  refine ⟨⟨place_base h pin r y z,place_x h pin r y z,place_y h pin r y z,speed_base h pin r y z,
    place_out h pin r y z,speed_out h pin r y z,df,?_,place_two h pin r y z e,?_⟩,?_,?_⟩
  · intro s k hk hu j
    exact arc_rule h pin r (marked r y z) (Nat.ne_of_gt hk) j (df s k hk hu j).hasDerivAt
  · intro s
    have d := (scaled h pin r s).transport bal (idx h s)
    simp only [ha] at d
    exact d
  · intro s n hn i
    rw [liveF,place,AtPoint.lower,AtPoint.lower,(sec (idx h s)).position n hn i]
  · intro s n hn i
    rw [liveV,speed,AtPoint.lower,AtPoint.lower,(sec (idx h s)).velocity n hn i]

end QSR.Integration.Ord.Lead.Perm.Body
