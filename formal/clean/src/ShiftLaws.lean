import Radial
import Mathlib.Analysis.Calculus.MeanValue

/-! Two compatibility conditions on a translated collar. These statements
need no arithmetic information about the angular velocities. -/
noncomputable section
namespace QSR.Slice
open Filter Set MeasureTheory
open scoped Topology

theorem shift_add (v : Dir) (a b : ℝ) :
    shift v (a+b) = shift v a + shift v b := by
  simp only [shift,add_mul,AddCircle.coe_add]
  rfl

theorem shift_zero (v : Dir) : shift v 0 = 0 := by
  simp [shift,AddCircle.coe_zero]

theorem affine_bounded {f : Torus → ℝ} (hf : Continuous f)
    {v : Dir} {a b : ℝ} {y : Torus}
    (eq : ∀ s, f (y+shift v s) = a+s*b) : b = 0 := by
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  by_contra ne
  have bound := hc (y+shift v ((c+1-a)/b)) (mem_univ _)
  rw [Real.norm_eq_abs,eq,div_mul_cancel₀ _ ne] at bound
  linarith [le_abs_self (a+(c+1-a))]

/-- T is a scalar on a collar. H is its angular derivative along v'(r).
The chain rule is imposed before proving the vanishing of this derivative. -/
structure Invariants (T : Cylinder) (v : ℝ → Dir) (r : ℝ) (b : Dir)
    (R H g : Torus → ℝ) : Prop where
  bounded : Continuous R
  translations : ∀ᶠ x in 𝓝 r, ∀ y t, T x (y + shift (v x) t) = T x y
  magnetic : ∀ y, HasDerivAt (fun t => T r (y + shift b t)) (g y) 0
  moving : ∀ y t, HasDerivAt (fun x => T x (y + shift (v x) t))
    (R (y + shift (v r) t) + t * H (y + shift (v r) t)) r

variable {T : Cylinder} {v : ℝ → Dir} {r : ℝ} {b : Dir} {R H g : Torus → ℝ}

theorem Invariants.invariant (a : Invariants T v r b R H g) (y : Torus) (s : ℝ) :
    H y = 0 ∧ R (y + shift (v r) s) = R y ∧ g (y + shift (v r) s) = g y ∧
      g (y + shift (v r) s) / R (y + shift (v r) s) = g y / R y := by
  have base (z : Torus) : HasDerivAt (fun x => T x z) (R z) r := by
    simpa only [shift_zero,add_zero,zero_mul] using a.moving z 0
  have rel (t : ℝ) : R (y + shift (v r) t) = R y+t*(-H y) := by
    let z := y+shift (v r) t
    have e : (fun x => T x z) =ᶠ[𝓝 r] (fun x => T x (z+shift (v x) (-t))) :=
      a.translations.mono fun _ h => (h z (-t)).symm
    have h := (base z).unique ((a.moving z (-t)).congr_of_eventuallyEq e)
    simpa only [z,add_assoc,← shift_add,add_neg_cancel,shift_zero,add_zero,neg_mul,mul_neg] using h
  have zero := neg_eq_zero.mp (affine_bounded a.bounded rel)
  have i : R (y + shift (v r) s) = R y := by rw [rel,zero,neg_zero,mul_zero,add_zero]
  have j : g (y + shift (v r) s) = g y := by
    have eq : (fun x => T r (y+shift (v r) s+shift b x)) = (fun x => T r (y+shift b x)) := by
      funext x
      rw [add_right_comm,a.translations.self_of_nhds]
    exact (a.magnetic _).unique ((a.magnetic y).congr_of_eventuallyEq (EventuallyEq.of_eq eq))
  exact ⟨zero,i,j,by rw [i,j]⟩

/-- A translation derivative has zero Haar integral. -/
theorem average_deriv {f h : Torus → ℝ} (hf : Continuous f) (hh : Continuous h)
    {v : Dir} (diff : ∀ y t, HasDerivAt (fun x => f (y+shift v x)) (h (y+shift v t)) t) :
    (∫ y, h y ∂haar) = 0 := by
  have e := corr_deriv haar (D:=fun _ => 1) continuous_const hf hh diff 0
  have ident (t : ℝ) : corr haar (fun _ => 1) f (shift v t) = ∫ y, f y ∂haar := by
    simp only [corr,one_mul,integral_add_right_eq_self]
  have eq := funext ident
  rw [eq] at e
  simpa only [corr,shift_zero,add_zero,one_mul] using
    e.unique (hasDerivAt_const (0:ℝ) (∫ y, f y ∂haar))

def AngularDerivative (v : Dir) (h : Torus → ℝ) : Prop :=
  Continuous h ∧ ∃ f : Torus → ℝ, Continuous f ∧
    ∀ y t, HasDerivAt (fun x => f (y+shift v x)) (h (y+shift v t)) t

theorem AngularDerivative.mean {v : Dir} {h : Torus → ℝ} (a : AngularDerivative v h) :
    (∫ y, h y ∂haar) = 0 := by
  obtain ⟨c,f,d,e⟩ := a
  exact average_deriv d c e

theorem deriv_mean {f h : Cylinder} (hf : Continuous (Function.uncurry f))
    (hh : Continuous (Function.uncurry h))
    (dif : ∀ x y, HasDerivAt (fun t => f t y) (h x y) x) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, f t y ∂haar) (∫ y, h x y ∂haar) x := by
  obtain ⟨c,hc⟩ := ((isCompact_closedBall x 1).prod (isCompact_univ (X:=Torus))).exists_bound_of_continuousOn
    hh.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=haar)
    (F:=f) (F':=h) (bound:=fun _ => c) zero_lt_one
    (Eventually.of_forall fun t => (cont_slice hf t).aestronglyMeasurable)
    (intC (cont_slice hf x)) (cont_slice hh x).aestronglyMeasurable
    (Eventually.of_forall fun y t ht => hc (t,y) ⟨Metric.ball_subset_closedBall ht,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun y t _ => dif t y)).2

/-- The density-weighted normal flux f is zero on one inner slice.
Only the divergence equation on the interval to the requested slice is needed. -/
theorem zero_flux {f h : Cylinder} {a z : ℝ}
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (dif : ∀ x y, HasDerivAt (fun t => f t y) (h x y) x)
    (inside : ∀ y, f a y = 0)
    (div : ∀ x ∈ Set.Ioo a z, ∃ g k : Torus → ℝ, AngularDerivative (1,0) g ∧
      AngularDerivative (0,1) k ∧ ∀ y, h x y + g y + k y = 0)
    (az : a < z) (δ : Torus → ℝ) (ρ : ℝ) (pos : 0 < ρ) (eq : ∀ y, f z y = ρ*δ y) :
    (∫ y, δ y ∂haar) = 0 := by
  have zero (x : ℝ) (hx : x ∈ Ioo a z) : (∫ y, h x y ∂haar) = 0 := by
    obtain ⟨g,k,ag,ak,d⟩ := div x hx
    have s : (∫ y, h x y + g y + k y ∂haar) = 0 := by simp_rw [d]; exact integral_zero _ _
    have i := intC (μ:=haar) (cont_slice hh x)
    have j := intC (μ:=haar) ag.1
    rw [integral_add (show Integrable (fun y => h x y+g y) haar from i.add j) (intC ak.1),
      integral_add i j,ag.mean,ak.mean,add_zero,add_zero] at s
    exact s
  obtain ⟨w,hw,p⟩ := exists_hasDerivAt_eq_slope (fun x => ∫ y, f x y ∂haar)
    (fun x => ∫ y, h x y ∂haar) az (cont_mean hf).continuousOn (fun x _ => deriv_mean hf hh dif x)
  rw [zero w hw,eq_comm,div_eq_zero_iff] at p
  have q := p.resolve_right (sub_ne_zero.mpr az.ne')
  simp_rw [eq,inside,integral_zero,sub_zero,integral_const_mul] at q
  exact (mul_eq_zero.mp q).resolve_left pos.ne'

end QSR.Slice
