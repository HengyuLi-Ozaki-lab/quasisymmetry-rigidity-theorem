import QSR.Release2.base.t1_carleman_mode

/-! Flat inner weights after using the outer estimate on Δu and its first
two Cartesian derivatives. The integer N includes the volume shift +1. -/
noncomputable section
namespace T1ShiftedMode
open T1CarlemanMode MeasureTheory Set

def slope (N : ℕ) (y : ℝ) := (N:ℝ)+1/4-y-y/(2*(1+y))
def curv (y : ℝ) := y+y/(2*(1+y)^2)
def third (y : ℝ) := -y+y*(y-1)/(2*(1+y)^3)
def fourth (y : ℝ) := y+y*(1-4*y+y^2)/(2*(1+y)^4)

theorem shifted_mass (N ell : ℕ) {y : ℝ} (yn : 0 ≤ y) (large : 1 ≤ slope N y) :
    let p := slope N y; let ν := (ell:ℝ)+1/2
    (1+y)*p^2/16 ≤ (p^2-ν^2)^2+4*p^2*curv y+(curv y)^2-fourth y := by
  intro p ν
  have den : 0 < 1+y := by linarith
  have d2 : 0 < 2*(1+y)^4 := by positivity
  have cp : y ≤ curv y := le_add_of_nonneg_right (by positivity)
  have b : fourth y ≤ y+y/2 := by
    unfold fourth
    apply add_le_add_left
    apply (div_le_iff₀ d2).mpr
    nlinarith only [yn, pow_nonneg yn 2,pow_nonneg yn 3,pow_nonneg yn 4,pow_nonneg yn 5]
  have g0 : 1 ≤ p^2 := by change 1 ≤ p at large; nlinarith only [large,sq_nonneg (p-1)]
  have g := mul_le_mul_of_nonneg_right g0 yn
  have g1 := mul_le_mul_of_nonneg_left cp (sq_nonneg p)
  by_cases small : y ≤ 1/8
  · have shift : 0 ≤ y/(2*(1+y)) := by positivity
    have ub : y/(2*(1+y)) ≤ y/2 := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg y]
    have gap : 1/4 ≤ |p-ν| := by
      rcases le_or_gt N ell with h|h
      · have le : (N:ℝ) ≤ ell := by exact_mod_cast h
        dsimp [p,ν,slope]; rw [abs_of_nonpos (by linarith)]; linarith
      · have le : (ell:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
        dsimp [p,ν,slope]; rw [abs_of_nonneg (by linarith)]; linarith
    have pos : 1 ≤ p := large
    have fn : 0 ≤ ν := by dsimp [ν]; positivity
    have mult := mul_le_mul gap (show p ≤ p+ν by linarith) (by linarith : 0 ≤ p) (abs_nonneg (p-ν))
    have mass : p/4 ≤ |p^2-ν^2| := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ p+ν)]; linarith
    have msq := pow_le_pow_left₀ (div_nonneg (zero_le_one.trans pos) (by norm_num : (0:ℝ) ≤ 4)) mass 2
    rw [sq_abs] at msq
    nlinarith only [msq,g,g1,b,sq_nonneg (curv y),yn]
  · have gh := mul_le_mul_of_nonneg_right (le_of_not_ge small) (sq_nonneg p)
    nlinarith only [g,g1,b,gh,sq_nonneg (curv y),sq_nonneg (p^2-ν^2),yn]

/-- The rational slope is the derivative of the actual shifted profile. -/
theorem shifted_profile_slope (N : ℕ) {A : ℝ} (amp : 0 ≤ A) (t : ℝ) :
    let y := fun u : ℝ => A*Real.exp (-u)
    HasDerivAt (fun u : ℝ => ((N:ℝ)+1/4)*u + y u + Real.log (1+y u)/2) (slope N (y t)) t := by
  intro y
  have e : HasDerivAt y (-y t) t := by simpa [y] using ((hasDerivAt_id t).neg.exp.const_mul A)
  have yn : 0 ≤ y t := mul_nonneg amp (Real.exp_pos _).le
  have nz : 1+y t ≠ 0 := by linarith
  have d := (((hasDerivAt_id t).const_mul ((N:ℝ)+1/4)).add e).add (((e.const_add 1).log nz).div_const 2)
  convert d using 1
  dsimp [slope]
  field_simp [nz]
  ring

theorem shifted_derivatives (N : ℕ) {A : ℝ} (amp : 0 ≤ A) (t : ℝ) :
    let y := fun u : ℝ => A*Real.exp (-u)
    HasDerivAt (fun u => slope N (y u)) (curv (y t)) t ∧
    HasDerivAt (fun u => curv (y u)) (third (y t)) t ∧
    HasDerivAt (fun u => third (y u)) (fourth (y t)) t := by
  intro y
  have e : HasDerivAt y (-y t) t := by simpa [y] using ((hasDerivAt_id t).neg.exp.const_mul A)
  have nn : 0 ≤ y t := mul_nonneg amp (Real.exp_pos _).le
  have dd : 1+y t ≠ 0 := by linarith
  have d := e.const_add 1
  refine ⟨?_,?_,?_⟩
  · have b := (e.const_sub ((N:ℝ)+1/4)).sub (e.div (d.const_mul 2) (by change 2*(1+y t)≠0; positivity))
    convert b using 1
    dsimp [curv]; field_simp [dd]; ring
  · have b := e.add (e.div ((d.pow 2).const_mul 2) (by change 2*(1+y t)^2≠0; positivity))
    convert b using 1
    dsimp [third]; field_simp [dd]; ring
  · have b := e.neg.add ((e.mul (e.sub_const 1)).div ((d.pow 3).const_mul 2)
      (by change 2*(1+y t)^3≠0; positivity))
    convert b using 1
    dsimp [fourth]; field_simp [dd]; ring

/-- Every angular degree obeys the same shifted weighted inequality. -/
theorem shifted_interval_energy {a b : ℝ} (ab : a ≤ b) (N ell : ℕ) {A : ℝ} (amp : 0 ≤ A)
    {f f₁ f₂ : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (cf₂ : Continuous f₂)
    (fa : f a = 0) (fb : f b = 0) (ga : f₁ a = 0) (gb : f₁ b = 0)
    (allowed : ∀ t ∈ Icc a b, 1 ≤ slope N (A*Real.exp (-t))) :
    let y := fun t : ℝ => A*Real.exp (-t)
    let p := fun t => slope N (y t)
    let ν := (ell:ℝ)+1/2
    (∫ t in a..b, (f₂ t)^2+2*((p t)^2+ν^2)*(f₁ t)^2+(1+y t)*(p t)^2/16*(f t)^2) ≤
      ∫ t in a..b, (f₂ t-2*p t*f₁ t+((p t)^2-ν^2-curv (y t))*f t)^2 := by
  intro y p ν
  have der := shifted_derivatives N amp
  have cy : Continuous y := continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have yn (t : ℝ) : 0 ≤ y t := mul_nonneg amp (Real.exp_pos _).le
  have den (t : ℝ) : 1+y t ≠ 0 := by linarith [yn t]
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (der t).1.continuousAt
  have c1 : Continuous (fun t => curv (y t)) := continuous_iff_continuousAt.mpr fun t => (der t).2.1.continuousAt
  have c4 : Continuous (fun t => fourth (y t)) := by unfold fourth; fun_prop (disch := intros; positivity)
  have cf := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have cg := continuous_iff_continuousAt.mpr (fun t => (hf₁ t).continuousAt)
  rw [variable_energy (fun t => (der t).1) (fun t => (der t).2.1) (fun t => (der t).2.2) c4 hf hf₁ cf₂ fa fb ga gb]
  change (∫ t in a..b, (f₂ t)^2+2*((p t)^2+ν^2)*(f₁ t)^2+(1+y t)*(p t)^2/16*(f t)^2) ≤
    ∫ t in a..b, (f₂ t)^2+(2*((p t)^2+ν^2)+4*curv (y t))*(f₁ t)^2+
      (((p t)^2-ν^2)^2+4*(p t)^2*curv (y t)+(curv (y t))^2-fourth (y t))*(f t)^2
  apply intervalIntegral.integral_mono_on ab
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro t ht
  have m := mul_le_mul_of_nonneg_right (shifted_mass N ell (yn t) (allowed t ht)) (sq_nonneg (f t))
  change (1+y t)*(p t)^2/16*(f t)^2 ≤ (((p t)^2-ν^2)^2+4*(p t)^2*curv (y t)+(curv (y t))^2-fourth (y t))*(f t)^2 at m
  have cpos : 0 ≤ curv (y t) := by have hn := yn t; dsimp only [curv]; positivity
  nlinarith only [m,mul_nonneg cpos (sq_nonneg (f₁ t))]

#print axioms shifted_profile_slope
#print axioms shifted_mass
#print axioms shifted_derivatives
#print axioms shifted_interval_energy
end T1ShiftedMode
