import Weight29

/-! Analytic representatives in the first filtered piece of a measured fiber.
Only one factor in a product may involve accelerations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

variable {d : Derivation ℂ K K} {x y : K}

def WeightTrack (v : Fiber d x y) (f : ℝ → ℝ) : Prop :=
  ∃ a : R, v.W 1 (inc a) ∧ ∀ s, a.val s = (f s : ℂ)

namespace WeightTrack
variable {v : Fiber d x y}
    {f g : ℝ → ℝ}

theorem of_base (v : Fiber d x y) (p : Tracks (layer d x y 1) f) :
    WeightTrack v f := by
  obtain ⟨a,ha,ea⟩ := p
  exact ⟨a,Fiber.W.of_mem ha,ea⟩

theorem add (p : WeightTrack v f) (q : WeightTrack v g) :
    WeightTrack v (fun s => f s + g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a+b,by rw [map_add]; exact ha.add hb,fun s => ?_⟩
  change a.val s + b.val s = _
  rw [ea,eb,Complex.ofReal_add]

theorem sub (p : WeightTrack v f) (q : WeightTrack v g) :
    WeightTrack v (fun s => f s - g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a-b,by rw [map_sub]; exact ha.sub hb,fun s => ?_⟩
  change a.val s - b.val s = _
  rw [ea,eb,Complex.ofReal_sub]

theorem neg (p : WeightTrack v f) : WeightTrack v (fun s => -f s) := by
  obtain ⟨a,ha,ea⟩ := p
  refine ⟨-a,by rw [map_neg]; exact ha.neg,fun s => ?_⟩
  change -a.val s = _
  rw [ea,Complex.ofReal_neg]

theorem mul (p : WeightTrack v f) (q : Tracks (layer d x y 1) g) :
    WeightTrack v (fun s => f s * g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a*b,by rw [map_mul]; exact ha.right hb,fun s => ?_⟩
  change a.val s * b.val s = _
  rw [ea,eb,Complex.ofReal_mul]

theorem left (p : Tracks (layer d x y 1) f) (q : WeightTrack v g) :
    WeightTrack v (fun s => f s * g s) := by
  simp only [mul_comm (f _) (g _)]
  exact q.mul p

theorem div (p : WeightTrack v f) (q : Tracks (layer d x y 1) g)
    (hn : ∀ s, g s ≠ 0) : WeightTrack v (fun s => f s / g s) := by
  simp only [div_eq_mul_inv]
  exact p.mul (q.inv hn)

end WeightTrack

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

theorem weight_second (v : Fiber δ (inc (curvature h)) (inc (shear h)))
    (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => Lead.i (low m s)) ∧
    WeightTrack v (fun s => Lead.f (low m s)) := by
  have hx := pair_mem δ (inc (curvature h)) (inc (shear h)) (show 1 ≤ 1 by decide)
  have dt : deriv (deriv (J m)) = fun s =>
      (deriv (deriv (Pivot.k m)) s,deriv (deriv (S m)) s) := pair_iter h 2
  simp only [Lead.i,Lead.f,low,dt]
  refine ⟨⟨D^[2] (curvature h),?_,?_⟩,⟨D^[2] (shear h),?_,?_⟩⟩
  · rw [← iterate_inc]
    exact der _ hx.1
  · intro s
    exact congrFun (iter_lift 2 (f:=Pivot.k m) (fun t => (h.analytic t).2.1)) s
  · rw [← iterate_inc]
    exact der _ hx.2
  · intro s
    exact congrFun (iter_lift 2 (f:=S m) (fun t => (h.analytic t).2.2.2.2)) s

end QSR.Integration.Ord.AxisField
