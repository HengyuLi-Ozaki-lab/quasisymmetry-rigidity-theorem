import QSR.Release2.front_coordinates.physical_box
import QSR.Release2.front_coordinates.transverse_coordinates

noncomputable section
namespace QSR.FrontCoordinates.ActualChart
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCarleman QSR.FrontBox QSR.FrontVolume
open Function Filter Set Metric
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : Cyl→V} (c : ActualChart Ω B u p ψ y J r H F)

include c

/-- The triangular time change has an actual local left inverse. Its derivative is
injective even when the return period has nonzero radial derivative. -/
theorem normalized_differential {q : Cyl} (hq : q∈Icc 0 1 ×ˢ ball (0:ℝ×ℝ) r) :
    ContDiffAt ℝ ∞ (normalized F H) q ∧ Bijective (fderiv ℝ (normalized F H) q) := by
  let α := fun z : Cyl => H z.2.1
  let A := fun z : Cyl => (z.1*α z,z.2)
  let D := fun z : Cyl => (z.1/α z,z.2)
  have ir : q.2.1∈Ioo (-r) r := by
    have mem := hq.2
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at mem
    exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using mem.1)
  have h := c.periodSmooth.contDiffAt (isOpen_Ioo.mem_nhds ir)
  have sm (z : Cyl) (eq : z.2.1=q.2.1) : ContDiffAt ℝ ∞ α z := by
    exact (eq ▸ h).comp z (contDiffAt_fst.comp z contDiffAt_snd)
  have aq : ContDiffAt ℝ ∞ A q := (contDiffAt_fst.mul (sm q rfl)).prodMk contDiffAt_snd
  have nz : α q≠0 := (c.returns q.2 hq.2).1.ne'
  have smoothD : ContDiffAt ℝ ∞ D (A q) :=
    (contDiffAt_fst.div (sm (A q) rfl) nz).prodMk contDiffAt_snd
  have dd := smoothD.differentiableAt (by simp)
  have same : D ∘ A =ᶠ[𝓝 q] id := by
    filter_upwards [(sm q rfl).continuousAt.eventually_ne nz] with z hz
    change ((z.1*α z)/α z,z.2)=z
    rw [mul_div_cancel_right₀ _ hz]
  have inj : Injective (fderiv ℝ A q) := by
    have der := same.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp q dd (aq.differentiableAt (by simp)),fderiv_id] at der
    intro a b eq
    have v := congrArg (fun z : Cyl => (fderiv ℝ D (A q)) z) eq
    change (fderiv ℝ D (A q)).comp (fderiv ℝ A q) a=(fderiv ℝ D (A q)).comp (fderiv ℝ A q) b at v
    rwa [der] at v
  have bij : Bijective (fderiv ℝ A q) :=
    ⟨inj,LinearMap.injective_iff_surjective.mp (show Injective (fderiv ℝ A q).toLinearMap from inj)⟩
  have mem : A q∈J ×ˢ ball 0 r := ⟨c.at_normalized_time hq,hq.2⟩
  have sf := c.smooth.contDiffAt ((c.patch.timeOpen.prod isOpen_ball).mem_nhds mem)
  refine ⟨sf.comp q aq,?_⟩
  change Bijective (fderiv ℝ (F ∘ A) q)
  rw [fderiv_comp q (sf.differentiableAt (by simp)) (aq.differentiableAt (by simp))]
  exact (c.nonsingular _ mem).comp bij

/-- The same normalized marked coordinates instantiate the measure-change hypotheses.
The physical map agrees with the normalized flow as a germ even at the angular seam. -/
theorem physical_box :
    ∃ D : PhysicalBox, D.period=1 ∧ D.l₀= -(r/2) ∧ D.l₁=r/2 ∧ D.r₀= -(r/2) ∧ D.r₁=r/2 ∧
      ∀ x∈parameterBox (Icc (-(r/2)) (r/2)) (Icc (-(r/2)) (r/2)) (Icc 0 1),
        D.X =ᶠ[𝓝 x] normalized F H ∘ coordOrder :=
  box_from_normalized c.positive (fun _ h => (c.normalized_differential h).1)
    (fun _ h => (c.normalized_differential h).2) c.injective c.seam

#print axioms physical_box
end QSR.FrontCoordinates.ActualChart
