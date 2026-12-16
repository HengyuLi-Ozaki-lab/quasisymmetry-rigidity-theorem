import DCSigned

/-! Supply all geometric inputs to the shifted estimate. The remaining
transport statement is posed on a scalar cutoff independent of the phase
parameter t. Its radius may shrink below any specified small radius. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.Current
open QSR.Weighted QSR.Collar QSR.GradedFront QSR.OuterPairing QSR.FrontCramer
open MeasureTheory Set Filter Metric QSR.Source QSR.Slice
open scoped ContDiff Topology

variable {Ω W Z : Set V} {B : Target.Field} {p ψ : Scalar}
  {a o w : V} {α r s l : ℝ} {q : Smooth}

theorem band_mono (h : r ≤ s) : band Ω ψ w r ⊆ band Ω ψ w s :=
  fun _ hx => ⟨hx.1,hx.2.trans h⟩

theorem band_room (ho : Domain Ω) (hf : Flux Ω B p ψ) (side : LowerSide Ω B ψ a o α w)
    (wo : IsOpen W) (wl : level Ω ψ w ⊆ W) (zo : IsOpen Z) (zl : level Ω ψ w ⊆ Z) :
    ∃ R : ℝ, 0 < R ∧ R < |ψ w-α| ∧ band Ω ψ w R ⊆ Ω ∩ W ∩ Z := by
  have ins : level Ω ψ w ⊆ Ω :=
    (tokamak_regular_level_geometry ho hf side.inside side.regular).2.1
  obtain ⟨δ,hδ,inc⟩ := narrow_bands ho hf ((ho.isOpen.inter wo).inter zo)
    (subset_inter (subset_inter ins wl) zl)
  have h : 0 < min δ |ψ w-α| := lt_min hδ side.away
  have half := half_lt_self h
  exact ⟨_,half_pos h,half.trans_le (min_le_right ..),inc _ (half.trans_le (min_le_left ..))⟩

structure Prepared (Ω W Z : Set V) (B : Target.Field) (p ψ : Scalar) (a o w : V)
    (l r : ℝ) (q χ : Smooth) : Prop where
  value : χ.value = cutValue Ω ψ w r
  within : band Ω ψ w r ⊆ Ω
  first : band Ω ψ w r ⊆ W
  second : band Ω ψ w r ⊆ Z
  compact : IsCompact (band Ω ψ w r)
  regular : ∀ x ∈ band Ω ψ w r, grad ψ x ≠ 0
  opened : IsOpen (strip Ω ψ w (r/4))
  covers : level Ω ψ w ⊆ strip Ω ψ w (r/4)
  included : strip Ω ψ w (r/4) ⊆ band Ω ψ w r
  positive : 0 < gain l r
  gap : ∀ y ∈ strip Ω ψ w (r/4), χ y = 1 ∧ gain l r ≤ tag q (baseline l r) y
  transported : ∀ x, act B χ.value x = 0
  cut : Cut (band Ω ψ w r) (corrected (K a o) B p) χ q (baseline l r)

theorem prepare (ho : Domain Ω) (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (side : LowerSide Ω B ψ a o α w) (hl : 0 < l)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w))))
    (hr : 0 < r) (small : r < |ψ w-α|) (inc : band Ω ψ w r ⊆ Ω ∩ W ∩ Z) :
    ∃ χ : Smooth, Prepared Ω W Z B p ψ a o w l r q χ := by
  have ins : band Ω ψ w r ⊆ Ω := fun _ h => (inc h).1.1
  have inz : band Ω ψ w r ⊆ Z := fun _ h => (inc h).2
  refine ⟨fluxCut ho hf hr ins,rfl,ins,fun _ h => (inc h).1.2,inz,band_compact ho hf w r,
    fun _ hx => regular_band side small hx,strip_open ho hf w _,
    strip_entire ho hf side.inside side.regular (by positivity),strip_band (by linarith),
    gain_positive hl hr,fun _ hx => gain_inner ho hf α hl hr ins inz phase hx,
    cut_advection ho hf hr ins,cut_support hf w hr,fun _ hx => smooth_corrected he a o (ins hx),
    fun _ hx => high_germ ho he hf side small hl hr ins inz phase hx⟩

theorem prepare_all (ho : Domain Ω) (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ)
    (side : LowerSide Ω B ψ a o α w) (wo : IsOpen W) (wl : level Ω ψ w ⊆ W)
    (zo : IsOpen Z) (zl : level Ω ψ w ⊆ Z) (hl : 0 < l)
    (phase : ∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w)))) :
    ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R →
      ∃ χ : Smooth, Prepared Ω W Z B p ψ a o w l r q χ := by
  obtain ⟨R,hR,sm,inc⟩ := band_room ho hf side wo wl zo zl
  exact ⟨R,hR,fun _ hr le => prepare ho he hf side hl phase hr (le.trans_lt sm)
    ((band_mono le).trans inc)⟩

def Transport (L : Set V) (B : Target.Field) (p ψ : Scalar) (a o : V)
    (χ q : Smooth) (b : ℝ) : Prop :=
  ∃ k : ℝ, 1 ≤ k ∧ ∀ cut : Cut L (corrected (K a o) B p) χ q b, ∀ᶠ t in atTop,
    let x := energy volume L (tag q b) χ.value (amp B p a o) t
    let d := energy volume L (tag q b) χ.value (act (K a o) ψ) t
    AngularData k x d ∨ RadialData k t x d (slopeEnergy t cut)

/-- At any sufficiently narrow full band, allow a further restriction.
The test function is fixed by its scalar profile. The actual Cut needed
on the right is supplied by prepare. -/
def TransportOnly : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → ∀ α w, LowerSide Ω B ψ a o α w →
      flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
      ∀ (c : ℝ) (W : Set V), 1 ≤ c → IsOpen W → level Ω ψ w ⊆ W →
        (∀ y ∈ W, Controlled Ω B p ψ c y) →
        ∀ (q : Smooth) (Z : Set V) (l : ℝ), IsOpen Z → level Ω ψ w ⊆ Z →
          0 < l → (∀ x ∈ Z, q x = Real.exp (-l*(orientation ψ w α*(ψ x-ψ w)))) →
          ∀ R : ℝ, 0 < R → R < |ψ w-α| → band Ω ψ w R ⊆ Ω ∩ W ∩ Z →
          ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ χ : Smooth, χ.value = cutValue Ω ψ w r →
            Transport (band Ω ψ w r) B p ψ a o χ q (baseline l r)

theorem geometry_of_transport (h : TransportOnly) : GeometryInput := by
  intro Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl
  have nz : orientation ψ w α ≠ 0 := by
    rcases two_signs ψ w α with ha|ha <;> rw [ha] <;> norm_num
  refine ⟨orientation ψ w α,nz,?_⟩
  intro q Z l zo zl hl phase
  obtain ⟨R,hR,small,inc⟩ := band_room ho hq.flux side wo sub zo zl
  obtain ⟨r,hr,le,fit⟩ :=
    h Ω B p ψ u ho he hq a o cent α w side fl ac np c W hc wo sub ctrl q Z l zo zl hl phase
      R hR small inc
  obtain ⟨χ,t⟩ := prepare ho he hq.flux side hl phase hr (le.trans_lt small)
    ((band_mono le).trans inc)
  obtain ⟨k,hk,estimate⟩ := fit χ t.value
  exact ⟨_,_,χ,_,_,k,t.first,t.second,t.compact,t.opened,
    t.covers ⟨subset_closure side.inside,rfl⟩,t.included,t.positive,hk,t.gap,
    t.cut.support,t.cut.outer,estimate⟩

theorem sliceInput_of_transport (h : TransportOnly) : SliceInput :=
  sliceInput_of_geometry (geometry_of_transport h)

end QSR.DC
