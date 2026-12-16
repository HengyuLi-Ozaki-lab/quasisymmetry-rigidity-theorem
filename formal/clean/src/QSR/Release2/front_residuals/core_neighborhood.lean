import QSR.Release2.front_residuals.velocity_common

/-! Vanishing of the four concrete tests on a strict physical superlevel gives
actual rotation symmetry in an ambient neighborhood of every center-orbit point. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontBox QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport QSR.FrontResidual
open Filter Function Set Metric Matrix
open scoped Topology ContDiff
open private innerLabels from QSR.Release2.front_residuals.velocity_tuple

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

theorem PhysicalTests.center_orbit_neighborhood {f : PhysicalFamily ch a o} {sign ε cap α h hp : _}
    (box : CommonBox Ω B p ψ y r H F sign ε cap) (w : PhysicalTests f box.O box.D (2*box.b) α h hp)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {b₁ : ℝ} (lt₁ : b₁<1)
    (gone : ∀ x : V,b₁<tagPhase box.lam ε box.R box.L x → w.speed x=0 ∧ ∀ i,w.field i x=0) (t : ℝ) :
    {x : V | variation (K a o) B x=0 ∧ act (K a o) ψ x=0} ∈ 𝓝 (periodicPosition F H (t,0)) := by
  let φ := fun z : ℝ×ℝ => Real.exp (-box.lam*(sign*z.1+ε*z.2^2))
  let m := min h (min box.b (f.b/2))
  let W := ball (0:ℝ×ℝ) m ∩ φ ⁻¹' Ioi b₁
  have co : Continuous φ := by dsimp [φ]; fun_prop
  have op : IsOpen W := isOpen_ball.inter (isOpen_Ioi.preimage co)
  have inW : (0:ℝ×ℝ)∈W :=
    ⟨mem_ball_self (lt_min hp (lt_min box.pos (half_pos f.bp))),by simpa [φ] using lt₁⟩
  let E := periodicPosition F H
  have allgone (z : ℝ×ℝ) (hz : z∈W) (θ : ℝ) :
      w.speed (E (θ,z))=0 ∧ ∀ i,w.field i (E (θ,z))=0 := by
    have near : z∈closedBall (0:ℝ×ℝ) box.b :=
      ball_subset_closedBall (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hz.1)
    let τ := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 θ
    have tm : τ∈Ico (0:ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one _
    have same : E (τ,z)=E (θ,z) := by
      change QSR.FrontCoordinates.normalized F H (toIcoMod zero_lt_one 0 τ,z)=_
      rw [(toIcoMod_eq_self zero_lt_one).mpr (by simpa using tm)]; rfl
    obtain ⟨_,hr,hl⟩ := box.positions (τ,z) ⟨Ico_subset_Icc_self tm,near⟩
    apply gone
    change b₁<Real.exp (-box.lam*(box.R (E (θ,z))+ε*(box.L (E (θ,z))*box.L (E (θ,z)))))
    rw [←same,hr,hl,←pow_two]
    exact hz.2
  have peel (z : ℝ×ℝ) (hz : z∈W) (θ : ℝ) : variation (K a o) B (E (θ,z))=0 ∧ act (K a o) ψ (E (θ,z))=0 := by
    let l := totalPressure p B y+z.2
    let k := ψ y+z.1
    let R := fun x : ℝ => (x-ψ y,z.2)
    have cc : Continuous R := (continuous_id.sub continuous_const).prodMk continuous_const
    have base : R k=z := by simp [R,k]
    have eL : l-totalPressure p B y=z.2 := by simp [l]
    have eK : k-ψ y=z.1 := by simp [k]
    have ab := innerLabels (ball_subset_ball ((min_le_right ..).trans (min_le_right ..)) hz.1) (totalPressure p B y) (ψ y)
    have cell : (k-ψ y,l-totalPressure p B y)∈ball (0:ℝ×ℝ) (2*box.b) := by
      rw [eK,eL]
      apply ball_subset_ball (show m≤2*box.b by
        exact ((min_le_right ..).trans (min_le_left ..)).trans (by linarith [box.pos])) hz.1
    have one : tagBump h hp (k-ψ y,l-totalPressure p B y)≠0 := by
      rw [eK,eL]
      have core := ball_subset_closedBall (ball_subset_ball (min_le_left h (min box.b (f.b/2))) hz.1)
      rw [(tagBump h hp).one_of_mem_closedBall core]; exact one_ne_zero
    have Wnear : ∀ᶠ x in 𝓝 k,R x∈W := cc.continuousAt.eventually (op.mem_nhds (base.symm ▸ hz))
    have high := w.peel_complete_circle dom eq qs (l:=l) (k:=k) ab.1 ab.2 cell one (by
      filter_upwards [Wnear] with x hx
      intro θ i
      simpa only [pressureSlice,eL,E,R] using (allgone (R x) hx θ).2 i) (by
      intro θ
      simpa only [pressureSlice,eK,eL,E,Prod.mk.eta] using (allgone z hz θ).1) θ
    simpa only [pressureSlice,eK,eL,E,Prod.mk.eta] using high.symm
  have small := ch.restrict_radius (mul_pos (by norm_num : (0:ℝ)<2) box.pos) box.original
  have zero : (0:ℝ×ℝ)∈ball (0:ℝ×ℝ) (2*box.b) := mem_ball_self (mul_pos (by norm_num) box.pos)
  rw [←physical_chart_nhds small dom eq qs (q:=(t,0)) zero]
  change ∀ᶠ q : Param in 𝓝 (t,0), variation (K a o) B (E q)=0 ∧ act (K a o) ψ (E q)=0
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually (op.mem_nhds inW)] with q hq using peel q.2 hq q.1

#print axioms PhysicalTests.center_orbit_neighborhood
end QSR.FrontVelocity
