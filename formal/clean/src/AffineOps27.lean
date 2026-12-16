import Assembly26

/-! Evaluation on the genuine axis in the first differential layer and
in the module of functions whose product with the pole scale is integral.
There is no division by the pole scale. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

def ScaledTrack (O : ValuationSubring K) (e : K) (f : ℝ → ℝ) : Prop :=
  ∃ a : R, e * inc a ∈ O ∧ ∀ s, a.val s = (f s : ℂ)

namespace ScaledTrack
variable {O : ValuationSubring K} {e : K} {E : IntermediateField ℂ K}
    {f g : ℝ → ℝ}

theorem of_base (EV : ∀ x ∈ E, x ∈ O) (he : e ∈ O) (p : Tracks E f) :
    ScaledTrack O e f := by
  obtain ⟨a,ha,ea⟩ := p
  exact ⟨a,O.mul_mem _ _ he (EV _ ha),ea⟩

theorem add (p : ScaledTrack O e f) (q : ScaledTrack O e g) :
    ScaledTrack O e (fun s => f s + g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a+b,by rw [map_add,mul_add]; exact O.add_mem _ _ ha hb,fun s => ?_⟩
  change a.val s + b.val s = _
  rw [ea,eb,Complex.ofReal_add]

theorem sub (p : ScaledTrack O e f) (q : ScaledTrack O e g) :
    ScaledTrack O e (fun s => f s - g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a-b,by rw [map_sub,mul_sub]; exact O.sub_mem ha hb,fun s => ?_⟩
  change a.val s - b.val s = _
  rw [ea,eb,Complex.ofReal_sub]

theorem neg (p : ScaledTrack O e f) : ScaledTrack O e (fun s => -f s) := by
  obtain ⟨a,ha,ea⟩ := p
  refine ⟨-a,by rw [map_neg,mul_neg]; exact O.neg_mem _ ha,fun s => ?_⟩
  change -a.val s = _
  rw [ea,Complex.ofReal_neg]

theorem mul (EV : ∀ x ∈ E, x ∈ O) (p : ScaledTrack O e f) (q : Tracks E g) :
    ScaledTrack O e (fun s => f s * g s) := by
  obtain ⟨a,ha,ea⟩ := p
  obtain ⟨b,hb,eb⟩ := q
  refine ⟨a*b,by rw [map_mul,← mul_assoc]; exact O.mul_mem _ _ ha (EV _ hb),fun s => ?_⟩
  change a.val s * b.val s = _
  rw [ea,eb,Complex.ofReal_mul]

theorem left (EV : ∀ x ∈ E, x ∈ O) (p : Tracks E f) (q : ScaledTrack O e g) :
    ScaledTrack O e (fun s => f s * g s) := by
  simp only [mul_comm (f _) (g _)]
  exact q.mul EV p

theorem div (EV : ∀ x ∈ E, x ∈ O) (p : ScaledTrack O e f) (q : Tracks E g)
    (hn : ∀ s, g s ≠ 0) : ScaledTrack O e (fun s => f s / g s) := by
  simp only [div_eq_mul_inv]
  exact p.mul EV (q.inv hn)

end ScaledTrack

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

theorem affine_first :
    Tracks (L h 1) (fun s => Lead.k (low m s)) ∧
    Tracks (L h 1) (fun s => Lead.j (low m s)) ∧
    Tracks (L h 1) (fun s => Lead.d (low m s)) ∧
    Tracks (L h 1) (fun s => Lead.e (low m s)) := by
  have a := tracks_pair h (show 0 ≤ 1 by decide)
  have b := tracks_pair h (show 1 ≤ 1 by decide)
  have ds : deriv (J m) = fun s => (deriv (Pivot.k m) s,deriv (S m) s) := pair_iter h 1
  simp only [Lead.k,Lead.j,Lead.d,Lead.e,low,ds]
  exact ⟨a.1,a.2,b.1,b.2⟩

theorem affine_second {O : ValuationSubring K} {e : K}
    (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => Lead.i (low m s)) ∧
    ScaledTrack O e (fun s => Lead.f (low m s)) := by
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
