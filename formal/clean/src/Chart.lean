import Assembly
import Projection

/-! Feed the measured Frenet functions to the 25-constant coefficient solver.
The parameter interval has its real arclength coordinate, not magnetic time. -/
noncomputable section
namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.AxisData QSR.Projection QSR.Projection.Gauged
open Set Filter
open scoped Topology

structure Remaining where
  K₀ : ℝ
  C₂ : ℝ
  n₂ : ℝ
  p₂ : Fin 3 → ℝ
  m₂ : Fin 3 → ℝ
  f₃ : Fin 4 → ℝ
  m₃ : Fin 4 → ℝ
  f₄ : Fin 5 → ℝ

variable {Ω : Set V} {B : Target.Field} {ψ : Scalar}
namespace Mark
variable (m : Mark Ω B ψ)

def interval : Set ℝ := {s | (√m.h)⁻¹*s ∈ m.I}
def path : ℝ → V := unitCurve m.h m.γ
def D (f : m.interval → ℝ) (s : m.interval) :=
  deriv (fun t : ℝ => by classical exact if h : t ∈ m.interval then f ⟨t,h⟩ else 0) s.val

def params (r : Remaining) : Params ℝ m.interval :=
  ⟨fun s => curvature B (m.path s.val),fun s => magneticAxisShear B (m.path s.val),
   fun s => magneticAxisTorsion B (m.path s.val),m.D,m.a,m.b,m.lam,
   r.K₀,r.C₂,r.n₂,r.p₂,r.m₂,r.f₃,r.m₃,r.f₄⟩

theorem isOpen_interval : IsOpen m.interval :=
  m.arc.timeOpen.preimage (continuous_const.mul continuous_id)

theorem D_restrict (f : ℝ → ℝ) (s : m.interval) :
    m.D (fun t => f t.val) s = deriv f s.val := by
  classical
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [m.isOpen_interval.mem_nhds s.property] with t ht
  exact dif_pos ht

theorem a_ne : m.a ≠ 0 := left_ne_zero_of_mul m.laws.elliptic.ne'

theorem k_pos (r : Remaining) (s : m.interval) : 0 < (m.params r).k s :=
  (m.unit s.val s.property).positive

theorem shear_deriv (s : m.interval) :
    HasDerivAt (magneticAxisShear B ∘ m.path)
     (m.a⁻¹ * rhs m.a m.b m.lam (curvature B (m.path s.val))
        (w B m.a (m.path s.val)) (magneticAxisTorsion B (m.path s.val))) s.val := by
  have d := ((m.unit s.val s.property).riccati).const_mul m.a⁻¹
  apply d.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by simp [path,w,← mul_assoc,m.a_ne]

theorem first_curl (r : Remaining) (s : m.interval) :
    axialCurl (frame (m.params r)) s = m.lam := by
  let k := curvature B ∘ m.path
  let S := magneticAxisShear B ∘ m.path
  have kd : DifferentiableAt ℝ k s.val := (m.unit s.val s.property).analytic.2.1.differentiableAt
  have sd := m.shear_deriv s
  have zero : m.D 0 s = 0 := by
    simpa using m.D_restrict (fun _ => (0:ℝ)) s
  have prod : m.D (fun y => k y.val * S y.val) s =
      m.D (fun y => k y.val) s * S s.val + k s.val * m.D (fun y => S y.val) s := by
    rw [m.D_restrict (fun t => k t * S t),m.D_restrict k,m.D_restrict S]
    exact deriv_mul kd sd.differentiableAt
  rw [axialCurl_formula _ _ (m.k_pos r s).ne' zero prod]
  change 2*magneticAxisTorsion B (m.path s.val) + m.a / (k s.val)^2 +
    (k s.val)^2 * (m.b + m.a*(S s.val)^2 + m.D (fun y => S y.val) s) = m.lam
  have kn : k s.val ≠ 0 := (m.k_pos r s).ne'
  have an := m.a_ne
  rw [m.D_restrict S,sd.deriv]
  change 2*magneticAxisTorsion B (m.path s.val) + m.a / (k s.val)^2 +
    (k s.val)^2 * (m.b + m.a*(S s.val)^2 + m.a⁻¹ *
      rhs m.a m.b m.lam (k s.val) (m.a*S s.val) (magneticAxisTorsion B (m.path s.val))) = m.lam
  unfold rhs
  field_simp
  ring

def Tensors : Prop := ∃ r : Remaining, ∃ p q t, FourTensors (m.params r) p q t
def Rows : Prop := ∃ r : Remaining, six (frame (m.params r)) (layers (m.params r))

theorem tensors_iff_rows : m.Tensors ↔ m.Rows := by
  exact exists_congr fun r => (six_tensor_iff (m.params r) m.a_ne (fun s => (m.k_pos r s).ne')).symm

end Mark
end QSR.Integration
