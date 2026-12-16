import BodyMeasured

/-! Obtain all normalized equations from one moving real chart.
In particular there is one set of constants and all the derivatives used
in the position equation are witnessed derivatives. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor (balance_of_disks)

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}

def Realized (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) :=
  ∃ (l : Fin 5 → ℝ) (F W G : ℝ → Jets), Measured h pin r l F W G

theorem physical (h : Ready u m) (pin : Pivot.PinneyCase m)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u) :
    ∃ r : Remaining, m.Sections u p r ∧ m.CorrectRows r ∧ Entry m r ∧ Normal m r ∧
      Realized h pin r := by
  obtain ⟨r,l,c,q,P,C,A,H,q2,pro,slices⟩ := moving h ho he hq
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
  let a := Pivot.orient m * Pivot.f m^2
  let L := dividedForm a l
  let G := fun s : ℝ => (atTime h pin s).lower 1
    (Taylor.vecCoeff (Classical.choice ((sec (idx h s)).2.disk ho he hq pro)).B)
  have df := lower_of_slices h pin (marked r y z) slices (fun i => (sec i).2.position)
  refine ⟨r,stored,rows,e,n,L,place h pin r y z,speed h pin r y z,G,
    place_base h pin r y z,place_x h pin r y z,place_y h pin r y z,speed_base h pin r y z,
    place_out h pin r y z,speed_out h pin r y z,df,?_,place_two h pin r y z e,?_⟩
  · intro s k hk hu j
    exact arc_rule h pin r (marked r y z) (Nat.ne_of_gt hk) j (df s k hk hu j).hasDerivAt
  · intro s
    exact (scaled h pin r s).transport bal (idx h s)

end QSR.Integration.Ord.Lead.Perm.Body
