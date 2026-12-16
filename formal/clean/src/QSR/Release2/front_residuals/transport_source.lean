import QSR.Release2.front_coordinates.cartesian_rows_estimates

/-! Integrate the exact physical forcing at fixed flux and total pressure. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.FrontGreen QSR.CircleEnergy QSR.ProjectedTransport MeasureTheory Set
open scoped Interval ContDiff

theorem energy_cont {g : Cyl} (cg : Continuous g) : Continuous (energy 1 g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cg.pow 2) 0 1

theorem second_cont (U : Fin 3→Loop 1) : Continuous (secondEnergy 1 (fun i => (U i).val)) := by
  have c (i) := (U i).smooth
  exact (continuous_finset_sum _ fun i _ => (energy_cont (c i).continuous).add
    (energy_cont (dr_smooth (c i)).continuous)).add
    (continuous_finset_sum _ fun i _ => energy_cont (dr_smooth (dr_smooth (c i))).continuous)

theorem energy_pos (g : Cyl) (s : ℝ) : 0≤energy 1 g s :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

theorem first_le_second (U : Fin 3→Cyl) (s : ℝ) : firstEnergy 1 U s≤secondEnergy 1 U s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => energy_pos _ _)

theorem second_pos (U : Fin 3→Cyl) (s : ℝ) : 0≤secondEnergy 1 U s :=
  (Finset.sum_nonneg (fun i _ => add_nonneg (energy_pos (U i) s) (energy_pos (dr (U i)) s))).trans
    (first_le_second U s)

theorem energy_scale (c : ℝ→ℝ) (v : Cyl) (s : ℝ) :
    pair 1 (fun z => c z.1*v z) (fun z => c z.1*v z) s=c s^2*energy 1 v s := by
  simp only [pair,energy,pow_two]
  simp_rw [show ∀ t : ℝ,c s*v (s,t)*(c s*v (s,t))=(c s*c s)*(v (s,t)*v (s,t)) by intro t;ring,
    intervalIntegral.integral_const_mul]

/-- Full angular energy of the cutoff source, with the cutoff commutator retained. -/
theorem four_energy {v f g : Cyl} (cv : Continuous v) (cf : Continuous f) (cg : Continuous g)
    (x j h : ℝ) (s : ℝ) :
    (∫ t in (0:ℝ)..1,(x*(h*(v (s,t)+f (s,t))-g (s,t))+j*v (s,t))^2) ≤
      4*(x^2*h^2*(energy 1 v s+energy 1 f s)+x^2*energy 1 g s+j^2*energy 1 v s) := by
  let M (t : ℝ) := x^2*h^2*(v (s,t)^2+f (s,t)^2)+x^2*g (s,t)^2+j^2*v (s,t)^2
  have v' : Continuous (fun t : ℝ => v (s,t)) := cv.comp (continuous_const (y:=s) |>.prodMk continuous_id)
  have f' : Continuous (fun t : ℝ => f (s,t)) := cf.comp (continuous_const (y:=s) |>.prodMk continuous_id)
  have g' : Continuous (fun t : ℝ => g (s,t)) := cg.comp (continuous_const (y:=s) |>.prodMk continuous_id)
  have ih : Continuous M := ((continuous_const.mul ((v'.pow 2).add (f'.pow 2))).add
    (continuous_const.mul (g'.pow 2))).add (continuous_const.mul (v'.pow 2))
  have four (a b c d : ℝ) : (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have est := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
    (((continuous_const.mul ((continuous_const.mul (v'.add f')).sub g')).add
      (continuous_const.mul v')).pow 2 |>.intervalIntegrable 0 1)
    ((continuous_const (y:=(4:ℝ)) |>.mul ih).intervalIntegrable 0 1)
    (show ∀ t∈Icc (0:ℝ) 1,(x*(h*(v (s,t)+f (s,t))-g (s,t))+j*v (s,t))^2≤4*M t from by
      intro t _
      dsimp [M]
      linarith only [four (x*h*v (s,t)) (x*h*f (s,t)) (-x*g (s,t)) (j*v (s,t))])
  dsimp only [M] at est
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (((continuous_const (y:=x^2*h^2) |>.mul ((v'.pow 2).add (f'.pow 2))).add (continuous_const (y:=x^2) |>.mul (g'.pow 2))).intervalIntegrable 0 1)
      ((continuous_const (y:=j^2) |>.mul (v'.pow 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_add ((continuous_const (y:=x^2*h^2) |>.mul ((v'.pow 2).add (f'.pow 2))).intervalIntegrable 0 1)
      ((continuous_const (y:=x^2) |>.mul (g'.pow 2)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((v'.pow 2).intervalIntegrable 0 1) ((f'.pow 2).intervalIntegrable 0 1)] at est
  exact est

/-- Collect the bounded magnetic background coefficients after the angular integration. -/
theorem collect {A M N h v f g U x j : ℝ} (a : 0≤A) (m : 0≤M) (n : 0≤N)
    (hb : h^2≤A) (vn : 0≤v) (fnn : 0≤f) (un : 0≤U) (fb : f≤M*U) (gb : g≤N*U) :
    4*(x^2*h^2*(v+f)+x^2*g+j^2*v)≤
      (4*(1+A+A*M+N))*(x^2*(v+U)+j^2*v) := by
  have h1 := mul_le_mul_of_nonneg_right hb (add_nonneg vn fnn)
  have h2 := mul_le_mul_of_nonneg_left fb a
  have h3 : h^2*(v+f)+g≤A*v+(A*M+N)*U := by linarith only [h1,h2,gb]
  have h4 : A*v+(A*M+N)*U≤(1+A+A*M+N)*(v+U) := by
    nlinarith only [mul_nonneg (show 0≤1+A*M+N by positivity) vn,
      mul_nonneg (show 0≤1+A by positivity) un]
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg x)
  have h6 := mul_nonneg (show 0≤A+A*M+N by positivity) (mul_nonneg (sq_nonneg j) vn)
  linarith only [h5,h6]

#print axioms four_energy
#print axioms collect
end QSR.FrontResidual
