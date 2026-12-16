import Source22

/-! The nonzero pairing alternative in the original physical quantifiers. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.Rotation QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.GradedFront QSR.Source QSR.Collar QSR.Weighted
open QSR.FrontCramer QSR.OuterPairing QSR.TokamakMeridionalObstruction Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1300000

variable {Ω W : Set V} {B u : Target.Field} {p ψ : Scalar} {a o w : V}
    {α : ℝ}

theorem nonzero_window (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w) (an : a ≠ 0) (flat : flatH Ω B ψ w)
    (wo : IsOpen W) (wl : level Ω ψ w ⊆ W) (nz : pairing B u w ≠ 0) :
    Window W B p ψ a o w := by
  have en : orientation ψ w α ≠ 0 := by
    rcases two_signs ψ w α with ha|ha <;> rw [ha] <;> norm_num
  obtain ⟨β,s,R,fb⟩ := front_band ho he hq side an flat
  obtain ⟨q,Z,l,T,zo,zl,_,hl,_,phase,bd⟩ := physical_phase ho hq.flux side.inside side.regular en
  obtain ⟨S,hS,prep⟩ := prepare_pair ho he hq side wo wl zo zl hl phase (show (0:ℝ)<1 by norm_num)
  let r := min (min R |ψ w-α|) S /2
  have h := lt_min (lt_min fb.pos side.away) hS
  have hr : 0 < r := half_pos h
  have l1 := (half_lt_self h).trans_le (min_le_left ..)
  obtain ⟨χ,pair⟩ := prep r hr ((half_lt_self h).le.trans (min_le_right ..))
  obtain ⟨A,ha,b⟩ := bd _ pair.compact pair.second
  exact window_of_band ho he hq side fb pair hr (l1.trans_le (min_le_left ..))
    (l1.trans_le (min_le_right ..)) hl zo phase nz ha b

def ZeroFronts (Ω : Set V) (B u : Target.Field) (p ψ : Scalar) (a o : V) : Prop :=
  ∀ α w, LowerSide Ω B ψ a o α w →
    flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
    pairing B u w = 0 →
    ∀ (c : ℝ) (W : Set V), 1 ≤ c → IsOpen W → level Ω ψ w ⊆ W →
    (∀ y ∈ W, Controlled Ω B p ψ c y) → Window W B p ψ a o w

theorem fronts_iff_zero (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (an : a ≠ 0) :
    Fronts Ω B p ψ a o ↔ ZeroFronts Ω B u p ψ a o := by
  constructor
  · exact fun h α w side fl ac np _ => h α w side fl ac np
  intro h α w side fl ac np c W hc wo wl ctrl
  by_cases hz : pairing B u w = 0
  · exact h α w side fl ac np hz c W hc wo wl ctrl
  · exact nonzero_window ho he hq side an fl wo wl hz

def ZeroWindows : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → ZeroFronts Ω B u p ψ a o

theorem source_of_zero (h : ZeroWindows) : SourceInput :=
  fun Ω B p ψ u ho he hq a o cent =>
    (fronts_iff_zero ho he hq cent.1).mpr (h Ω B p ψ u ho he hq a o cent)

theorem witnesses_of_zero (h : ZeroWindows) : SourceWitnesses :=
  witnesses_iff.mp (Integration.weightedWitnesses_of_collarBound
    (collarBound_of_source (source_of_zero h)))

end QSR.DC.Rate
