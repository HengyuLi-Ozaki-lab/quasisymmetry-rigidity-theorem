import Comparison24
import Hit24

/-! The circular case, with a globally smooth monotone relabelling,
the prescribed generator and the boundary conclusion. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.Rotation QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.GradedFront QSR.Source QSR.Collar QSR.Weighted
open QSR.FrontCramer QSR.OuterPairing QSR.TokamakMeridionalObstruction Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1600000

variable {Ω W : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V} {α : ℝ}

theorem zero_window (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w) (an : a ≠ 0) (flat : flatH Ω B ψ w)
    (wo : IsOpen W) (wl : level Ω ψ w ⊆ W) (nz : pairing B u w = 0) :
    Window W B p ψ a o w := by
  have en : orientation ψ w α ≠ 0 := by
    rcases two_signs ψ w α with ha|ha <;> rw [ha] <;> norm_num
  obtain ⟨β,s,R,fb⟩ := front_band ho he hq side an flat
  obtain ⟨q,Z,l,T,zo,zl,_,hl,_,phase,bd⟩ := physical_phase ho hq.flux side.inside side.regular en
  obtain ⟨S,hS,prep⟩ := prepare_pair ho he hq side wo wl zo zl hl phase (show (0:ℝ)<1 by norm_num)
  obtain ⟨F,f,H,D,hH,hD,sectionData⟩ := hit_section ho he hq side.inside side.regular
  let r := min (min R D) S /2
  have h := lt_min (lt_min fb.pos hD) hS
  have hr : 0 < r := half_pos h
  have l1 := (half_lt_self h).trans_le (min_le_left ..)
  obtain ⟨χ,pair⟩ := prep r hr ((half_lt_self h).le.trans (min_le_right ..))
  obtain ⟨flow,pts⟩ := sectionData r hr (l1.trans_le (min_le_right ..))
  obtain ⟨A,ha,b⟩ := bd _ pair.compact pair.second
  apply zero_window_of_band (f:=f) ho he hq side fb pair (l1.trans_le (min_le_left ..))
    nz flow hH (fun x hx => (pts x hx).1) _ ha b
  intro x hx
  obtain ⟨s,hs,eq⟩ := (pts x hx).2
  exact ⟨s,hs,sub_eq_zero.mpr eq⟩

theorem all_zero_windows : ZeroWindows := by
  intro O B p ψ u ho he hq a o cent α w side fl _ _ z _ W _ wo wl _
  exact zero_window ho he hq side cent.1 fl wo wl z

theorem all_fronts : SourceInput := source_of_zero all_zero_windows

theorem circular_output (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (cent : Integration.Centered Ω ψ a o) :
    ClosedRotationOutput Ω B p ψ a o := by
  obtain ⟨an,r,rp,circle⟩ := cent
  exact (closed_iff_estimates ho he hq an rp circle).mpr
    (estimates_of_fronts ho he hq (all_fronts Ω B p ψ u ho he hq a o ⟨an,r,rp,circle⟩))

theorem circle : Integration.Circle := by
  rintro O B p ψ u ho he hq ⟨a,o,r,an,rp,cir⟩
  obtain ⟨F,_,_,_,sq,hk,_⟩ := circular_output ho he hq (a:=a) (o:=o) ⟨an,r,rp,cir⟩
  exact ⟨F ∘ ψ,K a o,sq,hk⟩

end QSR.DC.Rate
