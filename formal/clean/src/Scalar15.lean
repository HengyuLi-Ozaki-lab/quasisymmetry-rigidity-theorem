import Seven15
import Torsion14

/-! Transfer arclength calculations to ordinary subfields. All named
functions are finite along the real line. The containing field also has
elements with poles. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

def Tracks (L : IntermediateField ℂ K) (f : ℝ → ℝ) : Prop :=
  ∃ a : R, inc a ∈ L ∧ ∀ s, a.val s = (f s : ℂ)

namespace Tracks
variable {L U : IntermediateField ℂ K} {f g : ℝ → ℝ}

theorem mono (h : Tracks L f) (i : L ≤ U) : Tracks U f := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,i ha,ea⟩

theorem const (L : IntermediateField ℂ K) (c : ℝ) : Tracks L (fun _ => c) :=
  ⟨algebraMap ℂ R c,by rw [inc.commutes]; exact L.algebraMap_mem _,fun _ => rfl⟩

theorem add (p : Tracks L f) (q : Tracks L g) : Tracks L (fun s => f s + g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a+b,by rw [map_add]; exact add_mem ha hb,fun s => ?_⟩
  change a.val s + b.val s = _
  rw [ea,eb,Complex.ofReal_add]

theorem sub (p : Tracks L f) (q : Tracks L g) : Tracks L (fun s => f s - g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a-b,by rw [map_sub]; exact sub_mem ha hb,fun s => ?_⟩
  change a.val s - b.val s = _
  rw [ea,eb,Complex.ofReal_sub]

theorem neg (p : Tracks L f) : Tracks L (fun s => -f s) := by
  simpa only [zero_sub] using (const L 0).sub p

theorem mul (p : Tracks L f) (q : Tracks L g) : Tracks L (fun s => f s * g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a*b,by rw [map_mul]; exact mul_mem ha hb,fun s => ?_⟩
  change a.val s * b.val s = _
  rw [ea,eb,Complex.ofReal_mul]

theorem pow (p : Tracks L f) (n : ℕ) : Tracks L (fun s => f s ^ n) := by
  obtain ⟨a,ha,ea⟩ := p
  refine ⟨a^n,by rw [map_pow]; exact pow_mem ha n,fun s => ?_⟩
  change value s (a ^ n) = _
  rw [map_pow,Complex.ofReal_pow]
  exact congrArg (fun t : ℂ => t^n) (ea s)

theorem inv (q : Tracks L g) (hn : ∀ s, g s ≠ 0) : Tracks L (fun s => (g s)⁻¹) := by
  obtain ⟨b,hb,eb⟩ := q
  have n (s : ℝ) : b.val s ≠ 0 := by rw [eb]; exact Complex.ofReal_ne_zero.mpr (hn s)
  let c : R := ⟨fun s => (b.val s)⁻¹,fun s => (analytic b s).inv (n s)⟩
  have prod : c*b = 1 := Subtype.ext (funext fun s => inv_mul_cancel₀ (n s))
  refine ⟨c,?_,fun s => ?_⟩
  · have e : inc c * inc b = 1 := by rw [← map_mul,prod,map_one]
    rw [eq_inv_of_mul_eq_one_left e]
    exact inv_mem hb
  · show (b.val s)⁻¹ = _
    rw [eb,Complex.ofReal_inv]

theorem div (p : Tracks L f) (q : Tracks L g) (hn : ∀ s, g s ≠ 0) :
    Tracks L (fun s => f s / g s) := by
  simp only [div_eq_mul_inv]
  exact p.mul (q.inv hn)

theorem jet {x y : K} (hf : ∀ s, AnalyticAt ℝ f s) {n j : ℕ}
    (h : δ^[j] (inc (lift f hf)) ∈ layer δ x y n) :
    Tracks (layer δ x y n) (deriv^[j] f) := by
  rw [iterate_inc] at h
  exact ⟨D^[j] (lift f hf),h,fun s => congrFun (iter_lift j hf) s⟩

end Tracks
end QSR.Integration.Ord.AxisField
