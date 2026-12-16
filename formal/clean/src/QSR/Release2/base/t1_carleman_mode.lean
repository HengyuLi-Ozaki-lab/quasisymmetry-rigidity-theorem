import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The variable-weight commutator for each real spherical mode of the
three-dimensional Euclidean Laplacian, on the logarithmic radial interval. -/
noncomputable section
namespace T1CarlemanMode
open MeasureTheory Set

def symPart (freq : ℝ) (p f f₂ : ℝ → ℝ) (t : ℝ) := f₂ t + (p t ^ 2 - freq ^ 2) * f t
def skewPart (p p₁ f f₁ : ℝ → ℝ) (t : ℝ) := -(2*p t*f₁ t + p₁ t*f t)
def gain (p p₁ p₃ f f₁ : ℝ → ℝ) (t : ℝ) :=
  4*p₁ t*(f₁ t)^2 + (4*(p t)^2*p₁ t - p₃ t)*(f t)^2
def boundaryFlux (freq : ℝ) (p p₁ p₂ f f₁ : ℝ → ℝ) (t : ℝ) :=
  -2*p t*(f₁ t)^2 - 2*p₁ t*f t*f₁ t + p₂ t*(f t)^2 -
    2*p t*((p t)^2-freq^2)*(f t)^2

private theorem flux_derivative {p p₁ p₂ p₃ f f₁ f₂ : ℝ → ℝ} (freq t : ℝ)
    (hp : HasDerivAt p (p₁ t) t) (hp₁ : HasDerivAt p₁ (p₂ t) t) (hp₂ : HasDerivAt p₂ (p₃ t) t)
    (hf : HasDerivAt f (f₁ t) t) (hf₁ : HasDerivAt f₁ (f₂ t) t) :
    HasDerivAt (boundaryFlux freq p p₁ p₂ f f₁)
      (2*symPart freq p f f₂ t*skewPart p p₁ f f₁ t - gain p p₁ p₃ f f₁ t) t := by
  have d₁ := (hp.const_mul (-2)).mul (hf₁.pow 2)
  have d₂ := (((hp₁.const_mul 2).mul hf).mul hf₁)
  have d₃ := hp₂.mul (hf.pow 2)
  have d₄ := (((hp.const_mul 2).mul ((hp.pow 2).sub_const (freq^2))).mul (hf.pow 2))
  convert (((d₁.sub d₂).add d₃).sub d₄) using 1
  dsimp [boundaryFlux,symPart,skewPart,gain]
  ring

/-- An exact integrated identity on compactly supported radial tests (only
the endpoint values of f and its first derivative need to vanish). -/
theorem commutator_energy {a b freq : ℝ} {p p₁ p₂ p₃ f f₁ f₂ : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (p₁ t) t) (hp₁ : ∀ t, HasDerivAt p₁ (p₂ t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₃ t) t) (cp₃ : Continuous p₃)
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (cf₂ : Continuous f₂)
    (fa : f a = 0) (fb : f b = 0) (f₁a : f₁ a = 0) (f₁b : f₁ b = 0) :
    (∫ t in a..b, (symPart freq p f f₂ t + skewPart p p₁ f f₁ t)^2) =
    ∫ t in a..b, (symPart freq p f f₂ t)^2 + (skewPart p p₁ f f₁ t)^2 + gain p p₁ p₃ f f₁ t := by
  let S := symPart freq p f f₂
  let A := skewPart p p₁ f f₁
  let G := gain p p₁ p₃ f f₁
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have cp₁ : Continuous p₁ := continuous_iff_continuousAt.mpr fun t => (hp₁ t).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hf₁ t).continuousAt
  have cS : Continuous S := by unfold S symPart; fun_prop
  have cA : Continuous A := by unfold A skewPart; fun_prop
  have cG : Continuous G := by unfold G gain; fun_prop
  let R := fun t => 2*S t*A t - G t
  let E := fun t => S t^2 + A t^2 + G t
  have cR : Continuous R := by dsimp [R]; fun_prop
  have cE : Continuous E := by dsimp [E]; fun_prop
  have ri : IntervalIntegrable R volume a b := cR.intervalIntegrable _ _
  have flux := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t _ => flux_derivative freq t (hp t) (hp₁ t) (hp₂ t) (hf t) (hf₁ t)) ri
  have vanished : (∫ t in a..b, R t) = 0 := by simpa [boundaryFlux,fa,fb,f₁a,f₁b] using flux
  calc
    _ = ∫ t in a..b, E t + R t := intervalIntegral.integral_congr fun t _ => by
      change (S t + A t)^2 = E t + R t
      dsimp [E,R]; ring
    _ = _ := by rw [intervalIntegral.integral_add (cE.intervalIntegrable _ _) ri,vanished,add_zero]

/-- A nonnegative curvature and a bound on the fourth derivative of the
log-weight leave both genuine bulk terms in the separated energy. -/
theorem curvature_bound {a b freq : ℝ} (ab : a ≤ b) {p p₁ p₂ p₃ f f₁ f₂ : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (p₁ t) t) (hp₁ : ∀ t, HasDerivAt p₁ (p₂ t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₃ t) t) (cp₃ : Continuous p₃)
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (cf₂ : Continuous f₂)
    (fa : f a = 0) (fb : f b = 0) (f₁a : f₁ a = 0) (f₁b : f₁ b = 0)
    (fourth : ∀ t ∈ Icc a b, p₃ t ≤ 2*(p t)^2*p₁ t) :
    (∫ t in a..b, 4*p₁ t*(f₁ t)^2 + 2*(p t)^2*p₁ t*(f t)^2) ≤
    ∫ t in a..b, (symPart freq p f f₂ t + skewPart p p₁ f f₁ t)^2 := by
  rw [commutator_energy hp hp₁ hp₂ cp₃ hf hf₁ cf₂ fa fb f₁a f₁b]
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have cp₁ : Continuous p₁ := continuous_iff_continuousAt.mpr fun t => (hp₁ t).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hf₁ t).continuousAt
  apply intervalIntegral.integral_mono_on ab
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable
    dsimp [symPart,skewPart,gain]; fun_prop
  intro t ht
  dsimp [gain]
  nlinarith only [sq_nonneg (symPart freq p f f₂ t),sq_nonneg (skewPart p p₁ f f₁ t),
    mul_nonneg (sub_nonneg.mpr (fourth t ht)) (sq_nonneg (f t))]

/-- With constant slope, integration by parts also controls the full frozen
radial and angular symbol, uniformly in the choice of spherical harmonic. -/
theorem constant_energy {a b : ℝ} (q freq : ℝ) {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (fa : f a = 0) (fb : f b = 0) (f₁a : f₁ a = 0) (f₁b : f₁ b = 0) :
    (∫ t in a..b, (f₂ t - 2*q*f₁ t + (q^2-freq^2)*f t)^2) =
    ∫ t in a..b, (f₂ t)^2 + 2*(q^2+freq^2)*(f₁ t)^2 + (q^2-freq^2)^2*(f t)^2 := by
  let D := q^2-freq^2
  let L := fun t => (f₂ t-2*q*f₁ t+D*f t)^2
  let E := fun t => (f₂ t)^2+2*(q^2+freq^2)*(f₁ t)^2+D^2*(f t)^2
  let F := fun t => (-2*q)*(f₁ t)^2+(2*D)*f t*f₁ t-(2*q*D)*(f t)^2
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hf₁ t).continuousAt
  have cE : Continuous E := by dsimp [E]; fun_prop
  have cL : Continuous L := by dsimp [L]; fun_prop
  have der (t : ℝ) : HasDerivAt F (L t-E t) t := by
    have d₁ := ((hf₁ t).pow 2).const_mul (-2*q)
    have d₂ := (((hf t).const_mul (2*D)).mul (hf₁ t))
    have d₃ := ((hf t).pow 2).const_mul (2*q*D)
    convert ((d₁.add d₂).sub d₃) using 1
    dsimp [L,E,D]
    ring
  have ri := (cL.sub cE).intervalIntegrable (μ := volume) a b
  have T := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => der t) ri
  have Z : (∫ t in a..b, L t-E t) = 0 := by simpa [F,fa,fb,f₁a,f₁b] using T
  change (∫ t in a..b, L t) = ∫ t in a..b, E t
  rw [intervalIntegral.integral_sub (cL.intervalIntegrable _ _) (cE.intervalIntegrable _ _)] at Z
  exact sub_eq_zero.mp Z

/-- The quarter-integer slope avoids every half-integer spherical frequency
in dimension three. This is an estimate for actual radial integrals. -/
theorem half_integer_gap {a b : ℝ} (ab : a ≤ b) (N ell : ℕ) {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (fa : f a = 0) (fb : f b = 0) (f₁a : f₁ a = 0) (f₁b : f₁ b = 0) :
    let q : ℝ := N + 1/4
    let freq : ℝ := ell + 1/2
    (∫ t in a..b, (q/4)^2*(f t)^2 + 2*q^2*(f₁ t)^2 + (f₂ t)^2) ≤
      ∫ t in a..b, (f₂ t-2*q*f₁ t+(q^2-freq^2)*f t)^2 := by
  dsimp only
  let q : ℝ := N + 1/4
  let freq : ℝ := ell + 1/2
  have qpos : 0 ≤ q := by dsimp [q]; positivity
  have fpos : 0 ≤ freq := by dsimp [freq]; positivity
  have gap : 1/4 ≤ |q-freq| := by
    rcases le_or_gt N ell with h|h
    · have le : (N:ℝ) ≤ ell := by exact_mod_cast h
      rw [abs_of_nonpos (by dsimp [q,freq]; linarith : q-freq ≤ 0)]
      dsimp [q,freq]; linarith
    · have le : (ell:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by dsimp [q,freq]; linarith : 0 ≤ q-freq)]
      dsimp [q,freq]; linarith
  have mult := mul_le_mul gap (show q ≤ q+freq by linarith) qpos (abs_nonneg (q-freq))
  have root : q/4 ≤ |q^2-freq^2| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg qpos fpos)]
    nlinarith
  have sq := pow_le_pow_left₀ (div_nonneg qpos (by norm_num)) root 2
  rw [sq_abs] at sq
  change _ ≤ ∫ t in a..b, (f₂ t-2*q*f₁ t+(q^2-freq^2)*f t)^2
  rw [constant_energy q freq hf hf₁ cf₂ fa fb f₁a f₁b]
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hf₁ t).continuousAt
  apply intervalIntegral.integral_mono_on ab
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro t _
  change (q/4)^2*(f t)^2 + 2*q^2*(f₁ t)^2 + (f₂ t)^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg (f t)),
    mul_nonneg (sq_nonneg freq) (sq_nonneg (f₁ t))]

/-- An exact expansion retaining the frequency detuning and curvature in
the same integral. The curvature may vary across the radial interval. -/
theorem variable_energy {a b freq : ℝ} {p p₁ p₂ p₃ f f₁ f₂ : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (p₁ t) t) (hp₁ : ∀ t, HasDerivAt p₁ (p₂ t) t)
    (hp₂ : ∀ t, HasDerivAt p₂ (p₃ t) t) (cp₃ : Continuous p₃)
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (fa : f a = 0) (fb : f b = 0) (f₁a : f₁ a = 0) (f₁b : f₁ b = 0) :
    (∫ t in a..b, (f₂ t-2*p t*f₁ t+((p t)^2-freq^2-p₁ t)*f t)^2) =
      ∫ t in a..b, (f₂ t)^2 + (2*((p t)^2+freq^2)+4*p₁ t)*(f₁ t)^2 +
        (((p t)^2-freq^2)^2 + 4*(p t)^2*p₁ t + (p₁ t)^2 - p₃ t)*(f t)^2 := by
  let c := fun t => (p t)^2-freq^2-p₁ t
  let d := fun t => p₂ t-2*p t*((p t)^2-freq^2)
  let L := fun t => (f₂ t-2*p t*f₁ t+c t*f t)^2
  let E := fun t => (f₂ t)^2 + (2*((p t)^2+freq^2)+4*p₁ t)*(f₁ t)^2 +
    (((p t)^2-freq^2)^2+4*(p t)^2*p₁ t+(p₁ t)^2-p₃ t)*(f t)^2
  let F := fun t => -2*p t*(f₁ t)^2+2*c t*f t*f₁ t+d t*(f t)^2
  have der (t : ℝ) : HasDerivAt F (L t-E t) t := by
    have dc := (((hp t).pow 2).sub_const (freq^2)).sub (hp₁ t)
    have dd := (hp₂ t).sub (((hp t).const_mul 2).mul (((hp t).pow 2).sub_const (freq^2)))
    have d₁ := ((hp t).const_mul (-2)).mul ((hf₁ t).pow 2)
    have d₂ := ((dc.const_mul 2).mul (hf t)).mul (hf₁ t)
    have d₃ := dd.mul ((hf t).pow 2)
    convert ((d₁.add d₂).add d₃) using 1
    dsimp [L,E,c,d]
    ring
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have cp₁ : Continuous p₁ := continuous_iff_continuousAt.mpr fun t => (hp₁ t).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hf₁ t).continuousAt
  have cE : Continuous E := by dsimp [E]; fun_prop
  have cL : Continuous L := by dsimp [L,c]; fun_prop
  have ri := (cL.sub cE).intervalIntegrable (μ := volume) a b
  have T := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => der t) ri
  have Z : (∫ t in a..b, L t-E t) = 0 := by simpa [F,fa,fb,f₁a,f₁b] using T
  change (∫ t in a..b, L t) = ∫ t in a..b, E t
  rw [intervalIntegral.integral_sub (cL.intervalIntegrable _ _) (cE.intervalIntegrable _ _)] at Z
  exact sub_eq_zero.mp Z

private theorem model_mass (N ell : ℕ) {y : ℝ} (yn : 0 ≤ y)
    (large : 1 ≤ (N:ℝ)+1/4-y) :
    let p := (N:ℝ)+1/4-y
    let freq := (ell:ℝ)+1/2
    (1+y)*p^2/16 ≤ (p^2-freq^2)^2+4*p^2*y+y^2-y := by
  dsimp only
  let p := (N:ℝ)+1/4-y
  let freq := (ell:ℝ)+1/2
  change (1+y)*p^2/16 ≤ (p^2-freq^2)^2+4*p^2*y+y^2-y
  change 1 ≤ p at large
  have pbig : 1 ≤ p^2 := by nlinarith [sq_nonneg (p-1)]
  have gain := mul_le_mul_of_nonneg_right pbig yn
  by_cases small : y ≤ 1/4
  · have gap : 1/4 ≤ |p-freq| := by
      rcases le_or_gt N ell with h|h
      · have le : (N:ℝ) ≤ ell := by exact_mod_cast h
        dsimp [p,freq]; rw [abs_of_nonpos (by linarith)]; linarith
      · have le : (ell:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt h
        dsimp [p,freq]; rw [abs_of_nonneg (by linarith)]; linarith
    have fn : 0 ≤ freq := by dsimp [freq]; positivity
    have mult := mul_le_mul gap (show p ≤ p+freq by linarith) (by linarith : 0 ≤ p) (abs_nonneg (p-freq))
    have mass : p/4 ≤ |p^2-freq^2| := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ p+freq)]; linarith
    have msq := pow_le_pow_left₀ (div_nonneg (zero_le_one.trans large) (by norm_num : (0:ℝ) ≤ 4)) mass 2
    rw [sq_abs] at msq
    apply sub_nonneg.mp
    have h₁ := sub_nonneg.mpr msq
    have h₂ : 0 ≤ p^2*y-y := sub_nonneg.mpr (by simpa using gain)
    calc
      0 ≤ ((p^2-freq^2)^2-(p/4)^2) + (p^2*y-y) + (47/16:ℝ)*p^2*y + y^2 := by positivity
      _ = _ := by ring
  · have scalable := mul_le_mul_of_nonneg_left (le_of_not_ge small) (sq_nonneg p)
    apply sub_nonneg.mp
    have h₁ : 0 ≤ p^2*y-y := sub_nonneg.mpr (by simpa using gain)
    have h₂ := sub_nonneg.mpr scalable
    calc
      0 ≤ (p^2-freq^2)^2 + y^2 + (p^2*y-y) +
        (p^2*y-p^2*(1/4))/4 + (43/16:ℝ)*p^2*y := by positivity
      _ = _ := by ring

/-- One and the same nonconstant slope p=N+1/4-A exp(-t) controls every
angular degree, with an absolute constant, including the transition across
small and large curvature. This estimate is for the flat inner factor. -/
theorem convexified_mode_bound {a b : ℝ} (ab : a ≤ b) (N ell : ℕ) {amp : ℝ} (hamp : 0 ≤ amp)
    {f f₁ f₂ : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (cf₂ : Continuous f₂)
    (fa : f a = 0) (fb : f b = 0) (f₁a : f₁ a = 0) (f₁b : f₁ b = 0)
    (pbig : ∀ t ∈ Icc a b, 1 ≤ (N:ℝ)+1/4-amp*Real.exp (-t)) :
    let y := fun t : ℝ => amp*Real.exp (-t)
    let p := fun t => (N:ℝ)+1/4-y t
    let freq := (ell:ℝ)+1/2
    (∫ t in a..b, (f₂ t)^2 + 2*((p t)^2+freq^2)*(f₁ t)^2 + (1+y t)*(p t)^2/16*(f t)^2) ≤
    ∫ t in a..b, (f₂ t-2*p t*f₁ t+((p t)^2-freq^2-y t)*f t)^2 := by
  dsimp only
  let y := fun t : ℝ => amp*Real.exp (-t)
  let p := fun t => (N:ℝ)+1/4-y t
  let freq := (ell:ℝ)+1/2
  have dy (t : ℝ) : HasDerivAt y (-y t) t := by
    have h := (((hasDerivAt_id t).neg).exp).const_mul amp
    simpa [y] using h
  have dp (t : ℝ) : HasDerivAt p (y t) t := by
    simpa [p] using (dy t).const_sub ((N:ℝ)+1/4)
  have dny (t : ℝ) : HasDerivAt (fun u => -y u) (y t) t := by simpa using (dy t).neg
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cf₁ : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => (hf₁ t).continuousAt
  change (∫ t in a..b, (f₂ t)^2+2*((p t)^2+freq^2)*(f₁ t)^2+(1+y t)*(p t)^2/16*(f t)^2) ≤
    ∫ t in a..b, (f₂ t-2*p t*f₁ t+((p t)^2-freq^2-y t)*f t)^2
  rw [variable_energy dp dy dny cy hf hf₁ cf₂ fa fb f₁a f₁b]
  apply intervalIntegral.integral_mono_on ab
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro t ht
  have positive : 0 ≤ y t := mul_nonneg hamp (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_right (model_mass N ell positive (pbig t ht)) (sq_nonneg (f t))
  change (1+y t)*(p t)^2/16*(f t)^2 ≤ (((p t)^2-freq^2)^2+4*(p t)^2*y t+(y t)^2-y t)*(f t)^2 at h
  nlinarith only [h,mul_nonneg positive (sq_nonneg (f₁ t))]

#print axioms variable_energy
#print axioms convexified_mode_bound

#print axioms constant_energy
#print axioms half_integer_gap

#print axioms commutator_energy
#print axioms curvature_bound
end T1CarlemanMode
