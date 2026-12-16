import DCTie

/-! Closed transverse bands of the entire flux surface. The image of the
compact complement controls the radius uniformly, even when the prescribed
neighbourhood contains several charts. -/
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.LocalJet QSR.Target QSR.GradedFront
open Set Filter Metric
open scoped ContDiff Topology

variable {Ω G : Set V} {B : Target.Field} {p ψ : Scalar} {w x : V} {r : ℝ}

def band (Ω : Set V) (ψ : Scalar) (w : V) (r : ℝ) : Set V :=
  {x ∈ closure Ω | |ψ x - ψ w| ≤ r}

def strip (Ω : Set V) (ψ : Scalar) (w : V) (r : ℝ) : Set V :=
  {x ∈ Ω | |ψ x - ψ w| < r}

theorem continuous_flux (hf : Flux Ω B p ψ) : ContinuousOn ψ (closure Ω) :=
  fun _ hx => (smoothAt_of_near hf.smoothFlux hx).continuousAt.continuousWithinAt

theorem band_closed (hf : Flux Ω B p ψ) (w : V) (r : ℝ) : IsClosed (band Ω ψ w r) :=
  ((continuous_flux hf).sub continuousOn_const).abs.preimage_isClosed_of_isClosed
    isClosed_closure isClosed_Iic

theorem band_compact (ho : Domain Ω) (hf : Flux Ω B p ψ) (w : V) (r : ℝ) :
    IsCompact (band Ω ψ w r) :=
  ho.bounded.isCompact_closure.of_isClosed_subset (band_closed hf w r) (fun _ h => h.1)

theorem strip_open (ho : Domain Ω) (hf : Flux Ω B p ψ) (w : V) (r : ℝ) :
    IsOpen (strip Ω ψ w r) :=
  (((continuous_flux hf).mono subset_closure).sub continuousOn_const).abs.isOpen_inter_preimage
    ho.isOpen isOpen_Iio

theorem strip_entire (ho : Domain Ω) (hf : Flux Ω B p ψ) (hw : w ∈ Ω)
    (reg : grad ψ w ≠ 0) (hr : 0 < r) : level Ω ψ w ⊆ strip Ω ψ w r := by
  intro x hx
  exact ⟨(tokamak_regular_level_geometry ho hf hw reg).2.1 hx,by simpa [hx.2] using hr⟩

theorem strip_band {s : ℝ} (h : s ≤ r) : strip Ω ψ w s ⊆ band Ω ψ w r :=
  fun _ hx => ⟨subset_closure hx.1,hx.2.le.trans h⟩

theorem narrow_bands (ho : Domain Ω) (hf : Flux Ω B p ψ)
    (op : IsOpen G) (gl : level Ω ψ w ⊆ G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r, r < ε → band Ω ψ w r ⊆ G := by
  let E := closure Ω ∩ Gᶜ
  have ck : IsCompact E := ho.bounded.isCompact_closure.inter_right op.isClosed_compl
  have ci : IsCompact (ψ '' E) :=
    ck.image_of_continuousOn ((continuous_flux hf).mono inter_subset_left)
  have ot : ψ w ∈ (ψ '' E)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact hx.2 (gl ⟨hx.1,e⟩)
  obtain ⟨ε,hε,ball_in⟩ := Metric.mem_nhds_iff.mp (ci.isClosed.isOpen_compl.mem_nhds ot)
  refine ⟨ε,hε,?_⟩
  intro r hr x hx
  by_contra out
  exact ball_in (show ψ x ∈ ball (ψ w) ε from mem_ball.mpr
    ((Real.dist_eq _ _).trans_lt (hx.2.trans_lt hr))) ⟨x,⟨hx.1,out⟩,rfl⟩

theorem regular_band {a o : V} {α : ℝ} (side : LowerSide Ω B ψ a o α w)
    (small : r < |ψ w-α|) (hx : x ∈ band Ω ψ w r) : grad ψ x ≠ 0 := by
  intro zero
  have eq := side.axisValue x hx.1 zero
  have bad := hx.2.trans_lt small
  rw [eq,abs_sub_comm] at bad
  exact lt_irrefl _ bad

end QSR.DC
