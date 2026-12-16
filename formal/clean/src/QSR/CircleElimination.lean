import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section
namespace QSR.CircleElimination

open Matrix

abbrev Plane := ℝ × ℝ
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

private theorem mixed (P : Plane → ℝ) (y : ℝ) (hP : ContDiffAt ℝ 2 P (1, y)) :
    deriv (fun t : ℝ => fderiv ℝ P (1, t) (1, 0)) y =
      deriv (fun t : ℝ => fderiv ℝ P (t, y) (0, 1)) 1 := by
  have hD := (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hpartial (v : Plane) : HasFDerivAt (fun z => fderiv ℝ P z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ P) (1, y))) (1, y) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (1, y) hD.hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => fderiv ℝ P (1, t) (1, 0))
      (fderiv ℝ (fderiv ℝ P) (1, y) (0, 1) (1, 0)) y :=
    (hpartial (1, 0)).comp_hasDerivAt y ((hasDerivAt_const y (1 : ℝ)).prodMk (hasDerivAt_id y))
  have h₂ : HasDerivAt (fun t : ℝ => fderiv ℝ P (t, y) (0, 1))
      (fderiv ℝ (fderiv ℝ P) (1, y) (1, 0) (0, 1)) 1 :=
    (hpartial (0, 1)).comp_hasDerivAt (f := fun t : ℝ => (t, y)) 1
      ((hasDerivAt_id (1 : ℝ)).prodMk (hasDerivAt_const 1 y))
  rw [h₁.deriv, h₂.deriv]
  exact hP.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- A real trace-zero matrix with positive determinant has a nonzero
off-diagonal entry in the upper right, without a coordinate normalization. -/
theorem upper_right_ne_zero {L : M} (htr : L.trace = 0) (hdet : 0 < L.det) : L 0 1 ≠ 0 := by
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  intro h
  rw [h, zero_mul, sub_zero, eq_neg_of_add_eq_zero_right htr] at hdet
  nlinarith [sq_nonneg (L 0 0)]

/-- Compatibility of the two actual first partial derivatives eliminates
the vertical monomial and its second coefficient at every order j ≥ 2. -/
theorem vertical_monomial_eliminated (j : ℕ) (hj : 2 ≤ j) (P : Plane → ℝ)
    (hP : ContDiff ℝ 2 P) (L : M) (hL : L 0 1 ≠ 0) (c d : ℝ)
    (hX : ∀ x y : ℝ, fderiv ℝ P (x,y) (1,0) =
      -(j : ℝ) * c * x^(j-1) * (L 1 0*x + L 1 1*y))
    (hY : ∀ x y : ℝ, fderiv ℝ P (x,y) (0,1) =
      -d*x^j - (j : ℝ)*c*x^(j-1)*(L 0 0*x + L 0 1*y)) :
    c = 0 ∧ d = 0 := by
  have compat (y : ℝ) :
      -(j : ℝ)*c * L 1 1 =
      -d*(j : ℝ) - (((j : ℝ)*c)*((j-1 : ℕ) : ℝ) * (L 0 0 + L 0 1*y) + (j : ℝ)*c*L 0 0) := by
    have h := mixed P y hP.contDiffAt
    have hpx : (fun t : ℝ => fderiv ℝ P (1,t) (1,0)) =
        (fun t => (-(j : ℝ)*c)*(L 1 0 + L 1 1*t)) := by
      funext t
      simpa using hX 1 t
    have hpy : (fun t : ℝ => fderiv ℝ P (t,y) (0,1)) =
        (fun t => -d*t^j - ((j : ℝ)*c*t^(j-1))*(L 0 0*t + L 0 1*y)) := funext fun t => hY t y
    rw [hpx, hpy] at h
    have hx' := ((hasDerivAt_const y (L 1 0)).add ((hasDerivAt_id y).const_mul (L 1 1))).const_mul
      (-(j : ℝ)*c)
    have hy' := ((hasDerivAt_pow j (1 : ℝ)).const_mul (-d)).sub
      (((hasDerivAt_pow (j-1) (1 : ℝ)).const_mul ((j : ℝ)*c)).mul
        (((hasDerivAt_id (1 : ℝ)).const_mul (L 0 0)).add_const (L 0 1*y)))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hx'.deriv.symm.trans (h.trans hy'.deriv)
  have hprod : (j : ℝ) * ((j-1 : ℕ) : ℝ) * L 0 1 * c = 0 := by
    linear_combination compat 1 - compat 0
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hj1 : ((j-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show j-1 ≠ 0 by omega)
  have hc := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hj0 hj1) hL)
  refine ⟨hc, ?_⟩
  have hd := compat 0
  simpa [hc, hj0] using hd.symm

/-! The transverse coefficient at each order is a function of the angle and of
the transverse plane. All partial derivatives below are derivatives of these
functions, including the angular derivative evaluated at a fixed physical point. -/

abbrev Term := ℝ → Plane → ℝ

def dx (u : Plane → ℝ) (p : Plane) := fderiv ℝ u p (1,0)
def dy (u : Plane → ℝ) (p : Plane) := fderiv ℝ u p (0,1)
def dangle (u : Term) (φ : ℝ) (p : Plane) := deriv (fun t => u t p) φ

def Homogeneous (j : ℕ) (u : Term) : Prop :=
  ∀ φ t x y : ℝ, u φ (t*x,t*y) = t^j * u φ (x,y)

private theorem alongX {u : Plane → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => u (t,y)) (dx u (x,y)) x :=
  (hu (x,y)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t,y)) x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem alongY {u : Plane → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => u (x,t)) (dy u (x,y)) y :=
  (hu (x,y)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (x,t)) y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

/-- Homogeneity and the actual Y derivative isolate the unique vertical
displacement monomial, at all angles simultaneously. -/
theorem homogeneous_vertical {j : ℕ} {u : Term} (hh : Homogeneous j u)
    (hu : ∀ φ, Differentiable ℝ (u φ)) (hy : ∀ φ p, dy (u φ) p = 0) :
    ∀ φ x y : ℝ, u φ (x,y) = u φ (1,0) * x^j := by
  intro φ x y
  have hSlice := is_const_of_deriv_eq_zero
    (fun t => (alongY (hu φ) x t).differentiableAt)
    (fun t => (alongY (hu φ) x t).deriv.trans (hy φ (x,t))) y 0
  rw [hSlice]
  simpa [mul_comm] using hh φ x 1 0

private theorem homogeneous_zero {j : ℕ} (hj : 0 < j) {u : Term}
    (hh : Homogeneous j u) (hu : ∀ φ, Differentiable ℝ (u φ))
    (hx : ∀ φ p, dx (u φ) p = 0) (hy : ∀ φ p, dy (u φ) p = 0) : u = 0 := by
  have hmono := homogeneous_vertical hh hu hy
  funext φ p
  obtain ⟨x,y⟩ := p
  have hX := is_const_of_deriv_eq_zero (fun t => (alongX (hu φ) t 0).differentiableAt)
    (fun t => (alongX (hu φ) t 0).deriv.trans (hx φ (t,0))) 1 0
  rw [hmono φ x y, hX, hmono φ 0 0]
  simp [zero_pow (Nat.ne_of_gt hj)]

def linR (L : M) (p : Plane) := L 0 0*p.1 + L 0 1*p.2
def linZ (L : M) (p : Plane) := L 1 0*p.1 + L 1 1*p.2

/-- Coefficients of the cylindrical strain contracted with the invariant
reference field and the one volume equation. B is the axis field strength,
R is the axis radius and b₁ is the linear azimuthal field correction.
The normal equations retain all three unknown degree-j displacements and
the actual degree-(j+1) azimuthal coefficient. -/
structure CylindricalRows (j : ℕ) (B R : ℝ) (L : M) (b₁ r f z next : Term) : Prop where
  homF : Homogeneous j f
  homZ : Homogeneous j z
  diffF : ∀ φ, Differentiable ℝ (f φ)
  diffZ : ∀ φ, Differentiable ℝ (z φ)
  smoothNext : ∀ φ, ContDiff ℝ 2 (next φ)
  lowX : ∀ φ p, B * dx (f φ) p = 0
  lowY : ∀ φ p, B * dy (f φ) p = 0
  angular : ∀ φ p, (2*B/R)*(r φ p + dangle f φ p)
    + linR L p * dx (f φ) p + linZ L p * dy (f φ) p = 0
  volume : ∀ φ p, dx (r φ) p + dy (z φ) p = 0
  normalX : ∀ φ p, B*dx (next φ) p + (B/R)*(dangle r φ p - f φ p)
    + b₁ φ p * dx (f φ) p + 2 * linR L p * dx (r φ) p
    + linZ L p * (dy (r φ) p + dx (z φ) p) = 0
  normalY : ∀ φ p, B*dy (next φ) p + (B/R)*dangle z φ p
    + b₁ φ p * dy (f φ) p + linR L p * (dy (r φ) p + dx (z φ) p)
    + 2 * linZ L p * dy (z φ) p = 0

/-- One layer of the circular-axis induction, starting with the full extracted
coefficient rows, including the unknown next azimuthal term. -/
theorem circular_layer_eliminated {j : ℕ} (hj : 2 ≤ j) {B R : ℝ} (hB : B ≠ 0)
    (hR : R ≠ 0) {L : M} (htr : L.trace = 0) (hdet : 0 < L.det)
    {b₁ r f z next : Term} (h : CylindricalRows j B R L b₁ r f z next) :
    r = 0 ∧ f = 0 ∧ z = 0 := by
  have hfx φ p := (mul_eq_zero.mp (h.lowX φ p)).resolve_left hB
  have hfy φ p := (mul_eq_zero.mp (h.lowY φ p)).resolve_left hB
  have hf : f = 0 := homogeneous_zero (by omega) h.homF h.diffF hfx hfy
  have hr : r = 0 := by
    funext φ p
    have hA := h.angular φ p
    have hbr : 2*B/R ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hB) hR
    simpa [hf, dangle, dx, dy, hbr] using hA
  have hzy (φ p) : dy (z φ) p = 0 := by simpa [hr,dx] using h.volume φ p
  have hz := homogeneous_vertical h.homZ h.diffZ hzy
  refine ⟨hr, hf, ?_⟩
  funext φ p
  obtain ⟨x,y⟩ := p
  let c := z φ (1,0)
  let d := (B/R) * deriv (fun t => z t (1,0)) φ
  let P : Plane → ℝ := fun q => B * next φ q
  have hP : ContDiff ℝ 2 P := contDiff_const.mul (h.smoothNext φ)
  have hpx (q : Plane) : dx P q = B * dx (next φ) q := by
    simp [dx, P, fderiv_const_mul ((h.smoothNext φ).differentiable (by norm_num) q)]
  have hpy (q : Plane) : dy P q = B * dy (next φ) q := by
    simp [dy, P, fderiv_const_mul ((h.smoothNext φ).differentiable (by norm_num) q)]
  have hzx (u v : ℝ) : dx (z φ) (u,v) = (j : ℝ)*c*u^(j-1) := by
    have he : (fun t : ℝ => z φ (t,v)) = (fun t => c*t^j) := funext fun t => hz φ t v
    have hD := (alongX (h.diffZ φ) u v).deriv
    rw [he, ((hasDerivAt_pow j u).const_mul c).deriv] at hD
    rw [← hD]
    ring
  have hzφ (u v : ℝ) : dangle z φ (u,v) = deriv (fun t => z t (1,0)) φ * u^j := by
    unfold dangle
    rw [show (fun t => z t (u,v)) = (fun t => z t (1,0) * u^j) from funext fun t => hz t u v]
    exact deriv_mul_const_field _
  have killed := vertical_monomial_eliminated j hj P hP L
    (upper_right_ne_zero htr hdet) c d (by
      intro u v
      change dx P (u,v) = _
      rw [hpx]
      have hN := h.normalX φ (u,v)
      simp [hr, hf, dangle, dx, dy] at hN
      change B*dx (next φ) (u,v) + linZ L (u,v)*dx (z φ) (u,v) = 0 at hN
      rw [hzx] at hN
      dsimp [linZ] at hN
      linear_combination hN)
    (by
      intro u v
      change dy P (u,v) = _
      rw [hpy]
      have hN := h.normalY φ (u,v)
      simp only [hr, hf, Pi.zero_apply, dx, dy, fderiv_zero, ContinuousLinearMap.zero_apply,
        zero_add, mul_zero, add_zero] at hN
      change B * dy (next φ) (u,v) + (B/R)*dangle z φ (u,v)
        + linR L (u,v) * dx (z φ) (u,v) + 2 * linZ L (u,v) * dy (z φ) (u,v) = 0 at hN
      rw [hzy, mul_zero, add_zero, hzx, hzφ] at hN
      dsimp [d, linR] at *
      linear_combination hN)
  change z φ (x,y) = 0
  rw [hz]
  change c * x^j = 0
  rw [killed.1, zero_mul]

/-- Strong induction over the actual arrays of transverse coefficient
functions. Obtaining the base and the extracted rows from a physical smooth
chart is a separate geometric hypothesis. -/
theorem transverse_flatness {B R : ℝ} (hB : B ≠ 0) (hR : R ≠ 0)
    {L : M} (htr : L.trace = 0) (hdet : 0 < L.det)
    (b₁ : Term) (r f z : ℕ → Term)
    (base : ∀ j < 2, r j = 0 ∧ f j = 0 ∧ z j = 0)
    (rows : ∀ j, 2 ≤ j → (∀ i < j, r i = 0 ∧ f i = 0 ∧ z i = 0) →
      CylindricalRows j B R L b₁ (r j) (f j) (z j) (f (j+1))) :
    ∀ j, r j = 0 ∧ f j = 0 ∧ z j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : 2 ≤ j
    · exact circular_layer_eliminated hj hB hR htr hdet (rows j hj ih)
    · exact base j (by omega)

#print axioms upper_right_ne_zero
#print axioms vertical_monomial_eliminated
#print axioms homogeneous_vertical
#print axioms circular_layer_eliminated
#print axioms transverse_flatness

end QSR.CircleElimination
