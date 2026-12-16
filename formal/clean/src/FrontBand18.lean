import FrontAngle18

/-! The signed transverse coefficient and the dual angular coefficient
can use the same sufficiently small closed bands. A transverse vector
does not by itself supply transported translation coordinates. -/
noncomputable section
namespace QSR.DC
open QSR.Target QSR.LocalJet QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.FrontCramer
open QSR.FrontCramer.Turn Matrix Filter Set
open scoped ContDiff Topology
open private grad_smooth from QSR.RankNecessity

variable {Ω : Set V} {B u N : Target.Field} {p ψ : Scalar} {a o w x : V} {α : ℝ}

theorem angularForm_cont (hq : StrongQS Ω B p ψ u) (hx : x ∈ closure Ω)
    (reg : grad ψ x ≠ 0) (cn : ContinuousAt N x) (w : V) (α : ℝ) :
    ContinuousAt (angularForm u N ψ w α) x := by
  have sp := smoothAt_of_near hq.flux.smoothFlux hx
  have sg := grad_smooth sp
  have su := smoothAt_of_near hq.smoothU hx
  have sc := (crossCLM.contDiff.contDiffAt.comp x su).clm_apply sg
  have norm := (dotCLM.contDiff.contDiffAt.comp x sg).clm_apply sg
  have db : ContDiffAt ℝ ∞ (dualB u ψ) x :=
    (norm.inv (dotProduct_self_eq_zero.not.mpr reg)).smul
      (dotCLM.contDiff.contDiffAt.comp x sc)
  have sd : ContinuousAt (signedD ψ (orientation ψ w α)) x :=
    continuousAt_const.smul (sp.fderiv_right (m:=∞) (by simp)).continuousAt
  exact db.continuousAt.sub ((continuous_dual_apply db.continuousAt cn).smul sd)

structure FrontBand (Ω : Set V) (B u N : Target.Field) (p ψ : Scalar)
    (a o w : V) (α β s R : ℝ) : Prop where
  pos : 0 < R
  sign : s = 1 ∨ s = -1
  transverse : β ≠ 0
  pairing : B w ⬝ᵥ K a o w ≠ 0
  center : ∀ x ∈ level Ω ψ w, act N (totalPressure p B) x = β ∧
    angularForm u N ψ w α x (K a o x) =
      (B w ⬝ᵥ K a o w - rotationFluxCoefficient B ψ a o w * (B w ⬝ᵥ u w)) / strength B w
  laws : ∀ r, r < R → ∀ x ∈ band Ω ψ w r,
    let L := angularForm u N ψ w α x
    let σ := orientation ψ w α
    let T := totalPressure p B
    x ∈ Ω ∧ grad ψ x ≠ 0 ∧ signedD ψ σ x (N x) = 1 ∧
    |β| / 2 < |act N T x| ∧ L (N x) = 0 ∧ L (B x) = 1 ∧ L (u x) = 0 ∧
    fderiv ℝ T x = act N T x • signedD ψ σ x + act B T x • L ∧
    σ * act (K a o) ψ x + act B T x / act N T x * L (K a o x) =
      2 * (B x ⬝ᵥ corrected (K a o) B p x) / act N T x ∧
    (B w ⬝ᵥ u w = 0 → |(B w ⬝ᵥ K a o w) / strength B w| / 2 < s * L (K a o x))

theorem FrontBand.shrink {β s R r : ℝ} (h : FrontBand Ω B u N p ψ a o w α β s R)
    (hr : 0 < r) (le : r ≤ R) : FrontBand Ω B u N p ψ a o w α β s r :=
  ⟨hr,h.sign,h.transverse,h.pairing,h.center,fun t ht => h.laws t (ht.trans_le le)⟩

theorem FrontBand.positive {β s R : ℝ} (h : FrontBand Ω B u N p ψ a o w α β s R) :
    0 < |(B w ⬝ᵥ K a o w) / strength B w| / 2 := by
  have b : B w ≠ 0 := by
    intro e
    exact h.pairing (by rw [e,zero_dotProduct])
  exact half_pos (abs_pos.mpr
    (div_ne_zero h.pairing (dotProduct_self_eq_zero.not.mpr b)))

variable (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
  (side : LowerSide Ω B ψ a o α w) (an : a ≠ 0) (flat : flatH Ω B ψ w)
include ho he hq side an flat

theorem front_band_for (cont : ∀ x ∈ level Ω ψ w, ContinuousAt N x)
    (unit : ∀ x ∈ level Ω ψ w, ∀ᶠ y in 𝓝 x, signedD ψ (orientation ψ w α) y (N y) = 1) :
    ∃ β s R, FrontBand Ω B u N p ψ a o w α β s R := by
  let L := angularForm u N ψ w α
  obtain ⟨_,ins,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  obtain ⟨β,ne,center,R,hR,bounds⟩ := normal_band_for ho he hq side flat cont unit
  have data (x : V) (hx : x ∈ level Ω ψ w) :
      L x (N x) = 0 ∧ L x (B x) = 1 ∧ L x (u x) = 0 :=
    dualAngle_data ho he hq (ins hx) (reg x hx) (unit x hx).self_of_nhds
  have sign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ R' : ℝ, 0 < R' ∧
      ∀ r, r < R' → ∀ x ∈ band Ω ψ w r,
        B w ⬝ᵥ u w = 0 → |(B w ⬝ᵥ K a o w) / strength B w| / 2 < s * L x (K a o x) := by
    by_cases hz : B w ⬝ᵥ u w = 0
    · obtain ⟨_,_,s,hs,R',hr,e⟩ := front_angle_band ho he hq side an (flat 0) (flat 1) hz L
        (fun x hx => angularForm_cont hq hx.1 (reg x hx) (cont x hx) w α)
        (fun x hx => (data x hx).2.1) (fun x hx => (data x hx).2.2)
      exact ⟨s,hs,R',hr,fun r h x hx _ => e r h x hx⟩
    · exact ⟨1,Or.inl rfl,R,hR,fun _ _ _ _ hit => (hz hit).elim⟩
  obtain ⟨s,hs,R',hr,e⟩ := sign
  have nz := front_pairing_ne ho he hq side an flat w ⟨subset_closure side.inside,rfl⟩
  refine ⟨β,s,min R R',lt_min hR hr,hs,ne,nz,?_,?_⟩
  · intro x hx
    refine ⟨center x hx,?_⟩
    have I : B x ⬝ᵥ K a o x = B w ⬝ᵥ K a o w := front_pairing ho he hq side x hx
    have C := strongQS_regular_level_pairing ho he hq side.inside side.regular x hx.1 hx.2
    have H : strength B x = strength B w := flat 0 x hx
    rw [front_angle_K ho he hq side x hx _ (data x hx).2.1 (data x hx).2.2,
      I,C,H,front_flux_constant ho he hq side x hx]
  · intro r lt x hx
    obtain ⟨ix,rx,nx,lo⟩ := bounds r (lt.trans_le (min_le_left ..)) x hx
    have nT : act N (totalPressure p B) x ≠ 0 :=
      abs_pos.mp ((half_pos (abs_pos.mpr ne)).trans lo)
    obtain ⟨n,b,v⟩ := dualAngle_data ho he hq ix rx nx
    exact ⟨ix,rx,nx,lo,n,b,v,total_split ho he hq ix nx n b v,
      delta_plus_Dk ho he hq ix nx n b v nT a o,e r (lt.trans_le (min_le_right ..)) x hx⟩

theorem front_band : ∃ β s R, FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R := by
  obtain ⟨_,ins,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  apply front_band_for ho he hq side an flat
  · exact fun x hx =>
      continuousAt_const.smul (frame_smooth he hq (ins hx) (reg x hx)).2.continuousAt
  · intro x hx
    have g := (grad_smooth (smoothAt_of_near hq.flux.smoothFlux hx.1)).continuousAt.eventually_ne
      (reg x hx)
    filter_upwards [g] with y hy using signedNormal_unit hy w α

end QSR.DC
