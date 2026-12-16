import QSR.Release2.front_residuals.velocity_recovery

/-! The exact high-weight angular recovery used after the two source inequalities. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontBox QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport
open Filter Function Set Metric Matrix
open scoped Topology ContDiff

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r s : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

theorem PhysicalTests.recover_high_weight {f : PhysicalFamily ch a o} {O D α h hp}
    (w : PhysicalTests f O D s α h hp) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {l k sign lam ε : ℝ} (unit : |sign|=1) (lp : 0<lam) (ep : 0<ε)
    (orient : |k-α|-|ψ y-α|=sign*(k-ψ y))
    (hl : l∈around (totalPressure p B y) (f.b/2)) (hk : k∈around (ψ y) (f.b/2))
    (inside : (k-ψ y,l-totalPressure p B y)∈ball (0:ℝ×ℝ) s) :
    let Φ := fun x : ℝ => Real.exp (-lam*(sign*(x-ψ y)+ε*(l-totalPressure p B y)^2))
    let X := fun x θ => pressureSlice F H (ψ y) (l-totalPressure p B y) (x,θ)
    edgeWeight lam ε h<Φ k →
    (∀ x, (x-ψ y,l-totalPressure p B y)∈ball (0:ℝ×ℝ) s → edgeWeight lam ε h<Φ x →
       ∀ θ, w.speed (X x θ)=0 ∧ ∀ i, w.field i (X x θ)=0) →
    ∀ t, act (K a o) ψ (X k t)=0 ∧ variation (K a o) B (X k t)=0 := by
  intro Φ X high gone t
  by_cases known : |k-α| < |ψ y-α|
  · have inc := (half_lt_self f.bp).le
    obtain ⟨ct,cx,_,_,_⟩ := f.charts l (around_mono _ inc hl)
    let q := (k,t)
    have hx : ψ (ct.x q)=k := ct.flux q (around_mono _ inc hk)
    have reg := (ct.regular q (around_mono _ inc hk)).self_of_nhds
    have both := covered (ct.x q) reg.mem (hx.symm ▸ known)
    rw [cx] at both
    exact ⟨both.2,both.1⟩
  · have non : 0≤sign*(k-ψ y) := by linarith [le_of_not_gt known]
    have c := high_weight_core lp ep hp (cn (sign*(k-ψ y))) (cn (l-totalPressure p B y)) (x:=0)
      (by simpa only [tagPhase,expScale,add_val,cn_val,mul_val,square,Φ,pow_two] using high) non
    have pos : (sign*(k-ψ y),l-totalPressure p B y)∈ball (0:ℝ×ℝ) h := c
    have core : (k-ψ y,l-totalPressure p B y)∈ball (0:ℝ×ℝ) h := by
      simpa only [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,abs_mul,unit,one_mul] using pos
    have gate : tagBump h hp (k-ψ y,l-totalPressure p B y)≠0 := by
      rw [(tagBump h hp).one_of_mem_closedBall (ball_subset_closedBall core)]; exact one_ne_zero
    have cf : Continuous Φ := by dsimp [Φ]; fun_prop
    have cs : Continuous (fun x : ℝ => (x-ψ y,l-totalPressure p B y)) :=
      (continuous_id.sub continuous_const).prodMk continuous_const
    have near := (cf.continuousAt.eventually (isOpen_Ioi.mem_nhds high)).and
      (cs.continuousAt.eventually (isOpen_ball.mem_nhds inside))
    apply w.peel_complete_circle dom eq qs hl hk inside gate _ (fun θ => (gone k inside high θ).1) t
    filter_upwards [near] with x hx using fun θ => (gone x hx.2 hx.1 θ).2

#print axioms PhysicalTests.recover_high_weight
end QSR.FrontVelocity
