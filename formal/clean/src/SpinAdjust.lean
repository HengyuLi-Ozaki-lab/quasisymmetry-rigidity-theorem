import Spin

/-! Pullback of the oriented area under the label change and the choice of
angular derivative that imposes the normalized first density jet. -/
noncomputable section
namespace QSR.Integration.Plate
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Current Set Filter Matrix
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {c q : ℝ}
  {m : Mark Ω B Ψ} {R : Plane → V}

namespace Spin

variable {a b : ℝ} {H : Plane →L[ℝ] ℝ}

theorem area_scale (A : Plane →L[ℝ] V) (x y : Plane) :
    A x ×₃ A y = (x.1*y.2-x.2*y.1) • (A (1,0) ×₃ A (0,1)) := by
  have dec (z : Plane) : A z = z.1 • A (1,0) + z.2 • A (0,1) := by
    rw [←map_smul,←map_smul,←map_add]
    congr 1
    ext <;> simp
  rw [dec x,dec y]
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring

theorem tend (hp : 0 < a*b) : Tendsto (turn a b H) (𝓝 0) (𝓝 0) := by
  simpa only [orig] using (sm (H:=H) hp).continuous.tendsto 0

theorem pull_mass (hp : 0 < a*b) (smoothR : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w) :
    mass u c q (R ∘ turn a b H) =ᶠ[𝓝 0]
      fun z => mass u c q R (turn a b H z) * jac (turn a b H) z := by
  filter_upwards [(tend (H:=H) hp).eventually smoothR] with z hz
  have chain := fderiv_comp (𝕜:=ℝ) z (hz.differentiableAt (by simp))
    ((sm hp).differentiable (by simp) z)
  unfold mass area colAt
  rw [chain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    area_scale, dotProduct_smul, smul_eq_mul, mul_comm]
  rfl

theorem dmass (hp : 0 < a*b) (smoothR : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w)
    (unit : mass u c q R 0 = 1) (ms : smooth (mass u c q R)) (d : Plane) :
    fderiv ℝ (mass u c q (R ∘ turn a b H)) 0 d =
      fderiv ℝ (mass u c q R) 0 d + (-a*H (1,0)*d.2 + b*H (0,1)*d.1) := by
  have dm : DifferentiableAt ℝ (mass u c q R) (turn a b H 0) := by
    rw [orig]
    exact ms.self_of_nhds.differentiableAt (by simp)
  have pt := (sm (H:=H) hp).differentiable (by simp) (0:Plane)
  have jd := (jac_smooth (sm (H:=H) hp)).differentiable (by simp) (0:Plane)
  have step := (dm.hasFDerivAt.comp 0 pt.hasFDerivAt).mul jd.hasFDerivAt
  have der := step.congr_of_eventuallyEq (pull_mass (u:=u) (c:=c) (q:=q) hp smoothR)
  rw [der.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, orig, unit, jac_zero hp,
    dOrigin hp, djac hp, one_smul, add_comm]

theorem col_zero (hp : 0 < a*b) (smoothR : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w)
    (d : Plane) : colAt (R ∘ turn a b H) d 0 = colAt R d 0 := by
  have dr : DifferentiableAt ℝ R (turn a b H 0) := by
    rw [orig]
    exact smoothR.self_of_nhds.differentiableAt (by simp)
  unfold colAt
  rw [fderiv_comp 0 dr ((sm hp).differentiable (by simp) 0),
    ContinuousLinearMap.comp_apply, dOrigin hp, orig]

end Spin

theorem adjust (sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w)
    (orig : R 0 = m.x)
    (xCol : colAt R (1,0) 0 = label B m.x 1 0)
    (yCol : colAt R (0,1) 0 = label B m.x 0 1)
    (labels : ∀ᶠ z : Plane in 𝓝 0, (Ψ (R z) - Ψ m.x)/(c*q^2) = quad m.a m.b z)
    (unit : mass u c q R 0 = 1) (ms : smooth (mass u c q R)) :
    ∃ T : Plane → V, Unphased m u c q T := by
  let D := fderiv ℝ (mass u c q R) 0
  let H : Plane →L[ℝ] ℝ := (D (0,1) / m.a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((-1-D (1,0))/m.b) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hp := m.laws.elliptic
  obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp hp.ne'
  have hx : H (1,0) = D (0,1)/m.a := by simp [H]
  have hy : H (0,1) = (-1-D (1,0))/m.b := by simp [H]
  refine ⟨R ∘ Spin.turn m.a m.b H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [(Spin.tend (H:=H) hp).eventually sm] with z hz
    exact hz.comp z ((Spin.sm hp).contDiffAt)
  · rw [Function.comp_apply, Spin.orig, orig]
  · rw [Spin.col_zero hp sm,xCol]
  · rw [Spin.col_zero hp sm,yCol]
  · filter_upwards [(Spin.tend (H:=H) hp).eventually labels] with z hz
    exact hz.trans (Spin.labels hp z)
  · rw [(first _).1, Spin.dmass hp sm unit ms, hx, hy]
    change D (1,0) + _ = _
    simp only [mul_zero, zero_add, mul_one, mul_div_cancel₀ _ bn]
    ring
  · rw [(first _).2, Spin.dmass hp sm unit ms, hx, hy]
    change D (0,1) + _ = _
    simp only [mul_zero, add_zero, mul_one, neg_mul, mul_div_cancel₀ _ an, add_neg_cancel]

end QSR.Integration.Plate
