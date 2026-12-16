import NormalSplit18

/-! A positive lower bound on the whole band, not just along a fixed arc.
Use any continuous normalized transverse vector in a neighborhood of the
stopping level. The last theorem supplies one directly from the flux. -/
noncomputable section
namespace QSR.DC
open QSR.LocalJet QSR.Target QSR.GradedFront QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakMeridionalObstruction QSR.FrontCramer
open QSR.FrontCramer.Turn Set Filter Matrix
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private grad_smooth from QSR.RankNecessity

variable {Ω : Set V} {B u N : Target.Field} {p ψ : Scalar} {a o w x : V} {α σ : ℝ}

/-- A convenient signed transversal. It does not assert that the induced
flow carries the translation angles on one surface onto those of another. -/
def signedNormal (ψ : Scalar) (w : V) (α : ℝ) : Target.Field :=
  fun x => orientation ψ w α • fluxNormal ψ x

theorem signedNormal_unit (reg : grad ψ x ≠ 0) (w : V) (α : ℝ) :
    signedD ψ (orientation ψ w α) x (signedNormal ψ w α x) = 1 := by
  have n : fderiv ℝ ψ x (fluxNormal ψ x) = 1 := first_normal_flux reg
  change orientation ψ w α * fderiv ℝ ψ x (orientation ψ w α • fluxNormal ψ x) = 1
  rw [map_smul,smul_eq_mul,n]
  rcases two_signs ψ w α with h|h <;> simp [h]

def angularForm (u N : Target.Field) (ψ : Scalar) (w : V) (α : ℝ) (x : V) :=
  dualAngle u ψ (orientation ψ w α) x (N x)

theorem continuous_dual_apply {L : V → V →L[ℝ] ℝ} {X : Target.Field}
    (hL : ContinuousAt L x) (hX : ContinuousAt X x) :
    ContinuousAt (fun y => L y (X y)) x := by
  have ce : Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ce.continuousAt.comp (hL.prodMk_nhds hX)

theorem normal_band_for (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (side : LowerSide Ω B ψ a o α w) (fl : flatH Ω B ψ w)
    (cont : ∀ x ∈ level Ω ψ w, ContinuousAt N x)
    (unit : ∀ x ∈ level Ω ψ w, ∀ᶠ y in 𝓝 x, signedD ψ (orientation ψ w α) y (N y) = 1) :
    ∃ β : ℝ, β ≠ 0 ∧ (∀ x ∈ level Ω ψ w, act N (totalPressure p B) x = β) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r, r < R → ∀ x ∈ band Ω ψ w r, x ∈ Ω ∧ grad ψ x ≠ 0 ∧
        signedD ψ (orientation ψ w α) x (N x) = 1 ∧
        |β| / 2 < |act N (totalPressure p B) x| := by
  obtain ⟨μ,nz,eq⟩ := normal_front ho he hq side fl
  obtain ⟨_,inside,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  let β := orientation ψ w α * μ
  have ne : β ≠ 0 := by
    rcases two_signs ψ w α with h|h <;> simp [β,h,nz]
  have center : ∀ x ∈ level Ω ψ w, act N (totalPressure p B) x = β := by
    intro x hx
    rw [act,← eval_grad,eq x hx,dotProduct_smul,smul_eq_mul,eval_grad]
    have h : orientation ψ w α * fderiv ℝ ψ x (N x) = 1 := (unit x hx).self_of_nhds
    dsimp only [β]
    rcases two_signs ψ w α with z | z
    · rw [z,one_mul] at h
      rw [z,h,one_mul,mul_one]
    · rw [z,neg_one_mul,neg_eq_iff_eq_neg] at h
      rw [z,h,neg_one_mul,mul_neg_one]
  let G := {x ∈ Ω | grad ψ x ≠ 0 ∧ signedD ψ (orientation ψ w α) x (N x) = 1 ∧
      |β| / 2 < |act N (totalPressure p B) x|}
  refine ⟨β,ne,center,narrow_bands ho hq.flux (G:=interior G) (w:=w) isOpen_interior ?_ |>.imp ?_⟩
  · intro x hx
    have ix := inside hx
    have gr := (grad_smooth (smoothAt_of_near hq.flux.smoothFlux hx.1)).continuousAt.eventually_ne
      (reg x hx)
    have cn : ContinuousAt (act N (totalPressure p B)) x :=
      continuous_dual_apply ((total_smooth he ix).fderiv_right (m:=∞) (by simp)).continuousAt (cont x hx)
    have bound : ∀ᶠ y in 𝓝 x, |β| / 2 < |act N (totalPressure p B) y| :=
      continuousAt_const.eventually_lt cn.abs
        (show |β| / 2 < |act N (totalPressure p B) x| by
          rw [center x hx]; exact half_lt_self (abs_pos.mpr ne))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ho.isOpen.mem_nhds ix,gr,unit x hx,bound] with y iy ry ny by'
    exact ⟨iy,ry,ny,by'⟩
  · intro R h
    exact ⟨h.1,fun r hr _ hx => (interior_subset (s:=G)) (h.2 r hr hx)⟩

theorem normal_band (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (side : LowerSide Ω B ψ a o α w) (fl : flatH Ω B ψ w) :
    let N := signedNormal ψ w α
    let σ := orientation ψ w α
    let T := totalPressure p B
    let L := angularForm u N ψ w α
    ∃ β : ℝ, β ≠ 0 ∧ (∀ x ∈ level Ω ψ w, act N T x = β) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r, r < R → ∀ x ∈ band Ω ψ w r, x ∈ Ω ∧ grad ψ x ≠ 0 ∧
        signedD ψ σ x (N x) = 1 ∧ |β| / 2 < |act N T x| ∧
        L x (N x) = 0 ∧ L x (B x) = 1 ∧ L x (u x) = 0 ∧
        fderiv ℝ T x = act N T x • signedD ψ σ x + act B T x • L x ∧
        σ * act (K a o) ψ x + act B T x / act N T x * L x (K a o x) =
          2 * (B x ⬝ᵥ corrected (K a o) B p x) / act N T x := by
  intro N σ T L
  obtain ⟨_,inside,reg⟩ := tokamak_regular_level_geometry ho hq.flux side.inside side.regular
  have cont : ∀ x ∈ level Ω ψ w, ContinuousAt N x := fun x hx =>
    continuousAt_const.smul (frame_smooth he hq (inside hx) (reg x hx)).2.continuousAt
  have unit : ∀ x ∈ level Ω ψ w, ∀ᶠ y in 𝓝 x, signedD ψ σ y (N y) = 1 := by
    intro x hx
    have gr := (grad_smooth (smoothAt_of_near hq.flux.smoothFlux hx.1)).continuousAt.eventually_ne
      (reg x hx)
    filter_upwards [gr] with y hy using signedNormal_unit hy w α
  obtain ⟨β,nz,c,R,pos,all⟩ := normal_band_for ho he hq side fl cont unit
  refine ⟨β,nz,c,R,pos,?_⟩
  intro r hr x hx
  obtain ⟨ix,rx,nx,lo⟩ := all r hr x hx
  have nT : act N T x ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr nz)).trans lo)
  obtain ⟨n,b,v⟩ := dualAngle_data ho he hq ix rx nx
  exact ⟨ix,rx,nx,lo,n,b,v,total_split ho he hq ix nx n b v,
    delta_plus_Dk ho he hq ix nx n b v nT a o⟩

end QSR.DC
