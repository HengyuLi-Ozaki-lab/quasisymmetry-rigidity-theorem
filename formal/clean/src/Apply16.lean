import Rat16
import Assembly15

/-! Evaluation of a rational jet function in the physical fraction field.
Only the nonvanishing on the open curvature chart is needed. -/
noncomputable section
namespace QSR.Integration.Ord.JetRat
open QSR.Target QSR.LocalJet Lead
open AxisField (Tracks tracks_pair pair_iter)
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

theorem Rat.tracks {f : Jet → ℝ} (a : Rat f) (h : Ready u m) :
    Tracks (AxisField.L h 3) (fun s => f (jet m s)) := by
  have j1 : deriv (J m) = fun s => (deriv^[1] (Pivot.k m) s,deriv^[1] (S m) s) :=
    pair_iter h 1
  have j2 : deriv (deriv (J m)) = fun s =>
      (deriv^[2] (Pivot.k m) s,deriv^[2] (S m) s) := pair_iter h 2
  have j3 : deriv (deriv (deriv (J m))) = fun s =>
      (deriv^[3] (Pivot.k m) s,deriv^[3] (S m) s) := pair_iter h 3
  induction a with
  | const c => exact Tracks.const _ c
  | k => exact (tracks_pair h (show 0 ≤ 3 by decide)).1
  | j => exact (tracks_pair h (show 0 ≤ 3 by decide)).2
  | d => simp only [d,jet,low,j1]; exact (tracks_pair h (show 1 ≤ 3 by decide)).1
  | e => simp only [e,jet,low,j1]; exact (tracks_pair h (show 1 ≤ 3 by decide)).2
  | i => simp only [i,jet,low,j2]; exact (tracks_pair h (show 2 ≤ 3 by decide)).1
  | f => simp only [Lead.f,jet,low,j2]; exact (tracks_pair h (show 2 ≤ 3 by decide)).2
  | x => simp only [jet,j3]; exact (tracks_pair h (show 3 ≤ 3 by decide)).1
  | y => simp only [jet,j3]; exact (tracks_pair h (show 3 ≤ 3 by decide)).2
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | neg _ a => exact a.neg
  | mul _ _ a b => exact a.mul b
  | div _ _ n a b => exact a.div b (fun s => n _ (Pivot.positive h s).ne')
  | @congr u v _ eq a =>
    have b : (fun s => u (jet m s)) = fun s => v (jet m s) :=
      funext fun s => eq _ (Pivot.positive h s).ne'
    exact b ▸ a

end QSR.Integration.Ord.JetRat
