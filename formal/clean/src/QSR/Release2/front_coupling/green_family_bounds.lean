import QSR.Release2.front_coupling.projected_mean_bound

/-! Fixed-order Gårding-free energy bounds for angular integrals and
multipliers with a compact auxiliary label. All bounds are selected once. -/
noncomputable section
namespace QSR.ProjectedTransport
open QSR.FrontGreen Set MeasureTheory Filter Function
open scoped Topology ContDiff
open private circle_cauchy slice from QSR.Release2.front_coupling.green_bounds
set_option maxHeartbeats 1100000
variable {T L R : ℝ} {J : Type*} {Q : J→ℝ→ℝ}

/-- A common real bound on a family of coefficients, on the actual compact strip. -/
def SupBound (T L R : ℝ) {J : Type*} (k : J→Cyl) : Prop :=
  ∃ M≥0, ∀ j r, r∈Icc L R → ∀ t∈Icc 0 T, |k j (r,t)|≤M

theorem compact_sup {α : Type*} [TopologicalSpace α] {S : Set α} (comp : IsCompact S)
    {k : α→Cyl} (cont : ContinuousOn (Function.uncurry k) (S ×ˢ (Icc L R ×ˢ Icc 0 T)))
    (label : J→α) (inside : ∀ j, label j∈S) : SupBound T L R (fun j => k (label j)) := by
  obtain ⟨M,b⟩ := (comp.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn cont
  exact ⟨max 0 M,le_max_left ..,fun j r hr t h => (b (label j,r,t) ⟨inside j,hr,h⟩).trans (le_max_right ..)⟩

theorem const_sup (c : ℝ) : SupBound T L R (fun (_ : J) _ => c) :=
  ⟨|c|,abs_nonneg _,fun _ _ _ _ _ => le_rfl⟩

namespace BandBound
variable {f k : J→Cyl}
theorem mulFamily (ht : 0<T) (sk : ∀ j, Continuous (k j)) (sf : ∀ j, Continuous (f j))
    (unif : SupBound T L R k) (data : BandBound T L R Q f) : BandBound T L R Q (fun j => k j*f j) := by
  obtain ⟨M,_,bd⟩ := unif
  obtain ⟨N,n,hN⟩ := data
  refine ⟨M^2*N,mul_nonneg (sq_nonneg _) n,fun j r hr => ?_⟩
  have est := intervalIntegral.integral_mono_on (μ:=volume) ht.le
    ((((slice (sk j) r).mul (slice (sf j) r)).pow 2).intervalIntegrable ..)
    ((continuous_const.mul ((slice (sf j) r).pow 2)).intervalIntegrable ..)
    (show ∀ t∈Icc (0:ℝ) T, (k j (r,t)*f j (r,t))^2≤M^2*f j (r,t)^2 from fun t h => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((bd j r hr t h).trans (le_abs_self _))) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at est
  exact est.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hN j r hr) (sq_nonneg _))

theorem convFamily (ht : 0<T) (sk : ∀ j, Continuous (k j)) (sf : ∀ j, regular T (f j))
    (unif : SupBound T L R k) (data : BandBound T L R Q f) : BandBound T L R Q (fun j => FrontGreen.conv T (k j) (f j)) := by
  obtain ⟨M,_,bd⟩ := unif
  obtain ⟨N,n,hN⟩ := data
  refine ⟨(T^2*M^2)*N,by positivity,fun j r hr => ?_⟩
  let g := f j
  let K := k j
  have cK := sk j
  have cg := (sf j).1.continuous
  have cv : Continuous (FrontGreen.conv T K g) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 T
    exact (cK.comp (f:=fun q : (ℝ×ℝ)×ℝ => (q.1.1,q.2)) (by fun_prop)).mul
      (cg.comp (f:=fun q : (ℝ×ℝ)×ℝ => (q.1.1,q.1.2+q.2)) (by fun_prop))
  have each (θ : ℝ) : FrontGreen.conv T K g (r,θ)^2≤T*(M^2*energy T g r) := by
    have st := (slice cg r).comp ((continuous_const (y:=θ)).add continuous_id)
    have sq : (∫ t in (0:ℝ)..T, (K (r,t)*g (r,θ+t))^2)≤∫ t in (0:ℝ)..T, M^2*g (r,θ+t)^2 := by
      apply intervalIntegral.integral_mono_on (μ:=volume) ht.le (((slice cK r).mul st).pow 2 |>.intervalIntegrable ..)
        ((continuous_const.mul (st.pow 2)).intervalIntegrable ..)
      intro t h
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((bd j r hr t h).trans (le_abs_self _))) (sq_nonneg _)
    have period : Periodic (fun u => g (r,u)^2) T := fun u => congrArg (fun z : ℝ => z^2) ((sf j).2 r u)
    have shift : (∫ t in (0:ℝ)..T, g (r,θ+t)^2)=energy T g r := by
      rw [intervalIntegral.integral_comp_add_left (f:=fun u => g (r,u)^2),add_zero,period.intervalIntegral_add_eq θ 0,zero_add]
      rfl
    rw [intervalIntegral.integral_const_mul,shift] at sq
    exact (circle_cauchy ht ((slice cK r).mul st)).trans (mul_le_mul_of_nonneg_left sq ht.le)
  have est := intervalIntegral.integral_mono_on (μ:=volume) ht.le (((slice cv r).pow 2).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun θ _ => each θ)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at est
  change energy T (FrontGreen.conv T K g) r≤_ at est
  calc
    energy T (FrontGreen.conv T K g) r ≤ T*(T*(M^2*energy T g r)) := est
    _ = (T^2*M^2)*energy T g r := by ring
    _ ≤ (T^2*M^2)*(N*Q j r) := mul_le_mul_of_nonneg_left (hN j r hr) (by positivity)
    _ = (T^2*M^2*N)*Q j r := by ring

/-- Radial coefficient may be defined only near the band. In particular the
reciprocal of a mean needs no global extension away from its nonzero set. -/
theorem scaleFamily (ht : 0<T) {k : J→ℝ→ℝ} {g : J→Cyl}
    (unif : ∃ M≥0, ∀ j r, r∈Icc L R → |k j r|≤M) (data : BandBound T L R Q f)
    (eqn : ∀ j r, r∈Icc L R → ∀ t, g j (r,t)=k j r*f j (r,t)) : BandBound T L R Q g := by
  obtain ⟨M,_,b⟩ := unif
  obtain ⟨N,n,hN⟩ := data
  refine ⟨M^2*N,mul_nonneg (sq_nonneg _) n,fun j r hr => ?_⟩
  have eq : energy T (g j) r=(k j r)^2*energy T (f j) r := by simp only [energy,eqn j r hr,mul_pow,intervalIntegral.integral_const_mul]
  rw [eq,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((b j r hr).trans (le_abs_self _)))
    (intervalIntegral.integral_nonneg ht.le (fun t _ => sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hN j r hr) (sq_nonneg _))

end BandBound
end QSR.ProjectedTransport
