import FrontBand18

/-! Retain the common band for both geometric and pairing estimates. A tolerance is chosen first,
then the radius is allowed to shrink. Neither the radius nor the tolerance
depends on the Carleman parameter. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target QSR.TransverseFlux QSR.GradedFront
open QSR.RotationVariation QSR.FluxTransport QSR.Current
open QSR.OuterPairing QSR.FrontCramer QSR.Source Set

def FrontTransport : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → ∀ α w, LowerSide Ω B ψ a o α w →
      flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
      ∀ (c : ℝ) (W : Set V), 1 ≤ c → IsOpen W → level Ω ψ w ⊆ W →
        (∀ y ∈ W, Controlled Ω B p ψ c y) →
        ∀ (q : Smooth) (Z : Set V) (l : ℝ), IsOpen Z → level Ω ψ w ⊆ Z →
          0 < l → (∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w)))) →
          ∀ β s D, FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s D →
          ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r < D ∧
            ∀ χ : Smooth, PreparedPair Ω W Z B u p ψ a o w l r ε q χ →
              Transport (band Ω ψ w r) B p ψ a o χ q (baseline l r)


theorem pair_iff_front : PairTransport ↔ FrontTransport := by
  constructor
  · intro fit Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
      β s D data
    obtain ⟨ε,hε,go⟩ :=
      fit Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
    refine ⟨ε,hε,?_⟩
    intro R hR
    obtain ⟨r,hr,le,law⟩ := go (min R (D/2)) (lt_min hR (half_pos data.pos))
    exact ⟨r,hr,le.trans (min_le_left ..),(le.trans (min_le_right ..)).trans_lt
      (half_lt_self data.pos),law⟩
  · intro fit Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
    obtain ⟨β,s,D,data⟩ := front_band ho he hq side cent.1 fl
    obtain ⟨ε,hε,go⟩ :=
      fit Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
        β s D data
    refine ⟨ε,hε,?_⟩
    intro R hR
    obtain ⟨r,hr,le,_,law⟩ := go R hR
    exact ⟨r,hr,le,law⟩

theorem geometry_of_front (fit : FrontTransport) : GeometryInput :=
  geometry_of_pair (pair_iff_front.mpr fit)

end QSR.DC
