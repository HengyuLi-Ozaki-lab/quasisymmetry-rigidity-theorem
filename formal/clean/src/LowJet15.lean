import Dual15

noncomputable section
namespace QSR.Integration.Ord.AxisField.LowJet
open QSR.Target QSR.LocalJet Lead
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

abbrev Test (g : Low → ℝ) := Dual (L h 2) (low m) (shift ∘ low m) g

theorem coordinates :
    Test h k ∧ Test h j ∧ Test h d ∧ Test h e ∧ Test h i ∧ Test h f := by
  have a := tracks_pair h (show 0 ≤ 2 by decide)
  have b := tracks_pair h (show 1 ≤ 2 by decide)
  have c := tracks_pair h (show 2 ≤ 2 by decide)
  have ds : deriv (J m) = fun s => (deriv (Pivot.k m) s,deriv (S m) s) := pair_iter h 1
  have dt : deriv (deriv (J m)) = fun s =>
      (deriv (deriv (Pivot.k m)) s,deriv (deriv (S m)) s) := pair_iter h 2
  have t1 : Tracks (L h 2) (fun s => d (low m s)) := by
    simp only [d,low,ds]
    exact b.1
  have t2 : Tracks (L h 2) (fun s => e (low m s)) := by
    simp only [e,low,ds]
    exact b.2
  have u1 : Tracks (L h 2) (fun s => i (low m s)) := by
    simp only [i,low,dt]
    exact c.1
  have u2 : Tracks (L h 2) (fun s => f (low m s)) := by
    simp only [f,low,dt]
    exact c.2
  exact ⟨Dual.coordinate a.1 t1 (fun _ _ => rfl),Dual.coordinate a.2 t2 (fun _ _ => rfl),
    Dual.coordinate t1 u1 (fun _ _ => rfl),Dual.coordinate t2 u2 (fun _ _ => rfl),
    Dual.coordinate u1 (Tracks.const _ 0) (fun _ _ => rfl),
    Dual.coordinate u2 (Tracks.const _ 0) (fun _ _ => rfl)⟩

end QSR.Integration.Ord.AxisField.LowJet
