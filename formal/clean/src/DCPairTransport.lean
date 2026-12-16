import DCPair

/-! Transport on the two pairing branches. A tolerance is chosen first,
then the radius is allowed to shrink. Neither the radius nor the tolerance
depends on the Carleman parameter. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target QSR.TransverseFlux QSR.GradedFront
open QSR.RotationVariation QSR.FluxTransport QSR.Current
open QSR.OuterPairing QSR.FrontCramer QSR.Source Set

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar}
  {a o w : V} {α r l ε : ℝ} {q χ : Smooth}

theorem PairSplit.zero (t : PairSplit Ω B u ψ w r ε) (z : pairing B u w = 0) :
    ∀ x ∈ band Ω ψ w r, |pairing B u x| < ε := by
  rcases t with t|t
  · exact t.2
  · exact (t.1 z).elim

theorem PairSplit.nonzero (t : PairSplit Ω B u ψ w r ε) (z : pairing B u w ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < |pairing B u w| / 2 ∧
      ∀ x ∈ band Ω ψ w r, |pairing B u w| / 2 < σ * pairing B u x ∧
        |pairing B u w| / 2 < |pairing B u x| := by
  rcases t with t|⟨_,σ,sign,low⟩
  · exact (z t.1).elim
  refine ⟨σ,sign,half_pos (abs_pos.mpr z),?_⟩
  intro x hx
  refine ⟨low x hx,(low x hx).trans_le ?_⟩
  rcases sign with e|e
  · simpa [e] using le_abs_self (pairing B u x)
  · simpa [e] using neg_le_abs (pairing B u x)

structure PreparedPair (Ω W Z : Set V) (B u : Target.Field) (p ψ : Scalar) (a o w : V)
    (l r ε : ℝ) (q χ : Smooth) : Prop extends Prepared Ω W Z B p ψ a o w l r q χ where
  split : PairSplit Ω B u ψ w r ε
  generator : ∀ x, act u χ.value x = 0
  tangent : ∀ x ∈ band Ω ψ w r, act B q.value x = 0 ∧ act u q.value x = 0

theorem prepare_pair (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (side : LowerSide Ω B ψ a o α w) (wo : IsOpen W) (wl : level Ω ψ w ⊆ W)
    (zo : IsOpen Z) (zl : level Ω ψ w ⊆ Z) (hl : 0 < l)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R →
      ∃ χ : Smooth, PreparedPair Ω W Z B u p ψ a o w l r ε q χ := by
  obtain ⟨r₁,h₁,f⟩ := prepare_all ho he hq.flux side wo wl zo zl hl phase
  obtain ⟨r₂,h₂,g⟩ := pairing_split ho he hq side hε
  refine ⟨min r₁ (r₂/2),lt_min h₁ (half_pos h₂),?_⟩
  intro s hs le
  obtain ⟨χ,t⟩ := f s hs (le.trans (min_le_left ..))
  exact ⟨χ,t,g s ((le.trans (min_le_right ..)).trans_lt (half_lt_self h₂)),
    t.cut_generator ho he hq,fun _ hx => t.phase_tangent ho he hq zo phase hx⟩

/-- After the collar, phase and physical data are specified, one may
request any positive tolerance. Within an arbitrarily small width bound
choose a radius for which the transport estimate holds on prepared data. -/
def PairTransport : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → ∀ α w, LowerSide Ω B ψ a o α w →
      flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
      ∀ (c : ℝ) (W : Set V), 1 ≤ c → IsOpen W → level Ω ψ w ⊆ W →
        (∀ y ∈ W, Controlled Ω B p ψ c y) →
        ∀ (q : Smooth) (Z : Set V) (l : ℝ), IsOpen Z → level Ω ψ w ⊆ Z →
          0 < l → (∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w)))) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
            ∀ χ : Smooth, PreparedPair Ω W Z B u p ψ a o w l r ε q χ →
              Transport (band Ω ψ w r) B p ψ a o χ q (baseline l r)

theorem transport_of_pair (h : PairTransport) : TransportOnly := by
  intro Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
    R hR _ _
  obtain ⟨ε,hε,work⟩ :=
    h Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
  obtain ⟨S,hS,prep⟩ := prepare_pair ho he hq side wo sub zo zl hl phase hε
  obtain ⟨r,hr,le,fit⟩ := work (min R S) (lt_min hR hS)
  obtain ⟨χ,t⟩ := prep r hr (le.trans (min_le_right ..))
  refine ⟨r,hr,le.trans (min_le_left ..),?_⟩
  intro f hf
  have same : f = χ := by
    have e : f.value = χ.value := hf.trans t.value.symm
    cases f
    cases χ
    simp only [Smooth.mk.injEq]
    exact e
  rw [same]
  exact fit χ t

theorem geometry_of_pair (h : PairTransport) : GeometryInput :=
  geometry_of_transport (transport_of_pair h)

end QSR.DC
