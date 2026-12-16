import QSR.TokamakPrincipalScale
import QSR.TokamakWeightedOperator

/-! Pointwise variable-coefficient errors in the gradient and potential
parts of the physical Rellich quadratic form, with Euclidean lengths. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Matrix Set
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private abs_dot_bound from QSR.TokamakSmoothSymbol
open private matrixAction matrix_sym dot_d from QSR.TokamakRellich

private theorem len_nonneg (v : V) : 0 ≤ cartLength v := Real.sqrt_nonneg _
private theorem len_sq (v : V) : cartLength v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem len_add (v w : V) : cartLength (v+w) ≤ cartLength v + cartLength w := by
  apply le_of_sq_le_sq _ (add_nonneg (len_nonneg _) (len_nonneg _))
  rw [len_sq,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm w v]
  nlinarith [len_sq v,len_sq w,(le_abs_self _).trans (abs_dot_bound v w)]

/-- Euclidean operator inequalities for the actual matrix and its Jacobian.
D v is the derivative of the matrix in direction v. -/
structure MatrixControl (A : Jet) (D : V →L[ℝ] Jet) (δ M : ℝ) : Prop where
  delta : 0 ≤ δ
  bound : 0 ≤ M
  perturb : ∀ z, cartLength (A *ᵥ z - z) ≤ δ * cartLength z
  jacobian : ∀ v z, cartLength (D v *ᵥ z) ≤ M * cartLength v * cartLength z

private theorem matrix_length_of_entries (A : Jet) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i j, |A i j| ≤ B) (z : V) : cartLength (A *ᵥ z) ≤ 9*B*cartLength z := by
  have each (i : Fin 3) : |(A *ᵥ z) i| ≤ 3*B*cartLength z := by
    change |∑ j, A i j*z j| ≤ _
    calc
      _ ≤ ∑ j, |A i j*z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, B*cartLength z := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (h i j) ((norm_le_pi_norm z j).trans (physical_norm_bounds z).1) (abs_nonneg _) hB
      _ = _ := by simp; ring
  calc
    _ ≤ 3*‖A *ᵥ z‖ := (physical_norm_bounds _).2
    _ ≤ 3*(3*B*cartLength z) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity : 0 ≤ 3*B) (len_nonneg z))).mpr each
    _ = _ := by ring

/-- Conversion from the existing entrywise physical scale to honest Euclidean
operator inequalities. Constants are deliberately dimension-explicit. -/
theorem matrixControl_of_principal_scale {A : V → Jet} {o x : V} {O : Set V} {N : ℕ} {ρ C : ℝ}
    (scale : TokamakPrincipalScale A o O N ρ C) (one : 1 ≤ N) (inside : cartLength (x-o) < ρ)
    (da : DifferentiableAt ℝ A x) : MatrixControl (A x) (fderiv ℝ A x) (9*C*cartLength (x-o)) (9*C) := by
  have cp := scale.constant.le
  have rn := len_nonneg (x-o)
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro z
    have eq : A x *ᵥ z - z = (A x-1) *ᵥ z := by rw [sub_mulVec,one_mulVec]
    rw [eq]
    simpa only [mul_assoc] using matrix_length_of_entries (A x-1) (C*cartLength (x-o))
      (mul_nonneg cp rn) (scale.oscillation x inside) z
  · intro v z
    have bound (i j : Fin 3) : |(fderiv ℝ A x v) i j| ≤ C*cartLength v := by
      let e : Jet →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun a : Jet => a i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have fd := DFunLike.congr_fun ((e.hasFDerivAt.comp x da.hasFDerivAt).fderiv) v
      change fderiv ℝ (fun w => A w i j) x v = (fderiv ℝ A x v) i j at fd
      rw [← fd,← Real.norm_eq_abs]
      have d : ‖fderiv ℝ (fun w => A w i j) x‖ ≤ C := by
        simpa only [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] using
          scale.derivatives x inside i j 1 one
      exact ((fderiv ℝ (fun w => A w i j) x).le_opNorm v).trans
        (mul_le_mul d (physical_norm_bounds v).1 (norm_nonneg _) cp)
    simpa only [mul_assoc] using matrix_length_of_entries _ (C*cartLength v) (mul_nonneg cp (len_nonneg v)) bound z

def gradientBulk (A : Jet) (D : V →L[ℝ] Jet) (g : V) (H : V →L[ℝ] V) (m : ℝ) (X : V) : ℝ :=
  4*(H (A *ᵥ X) ⬝ᵥ (A *ᵥ X)) + 4*((D (A *ᵥ X) *ᵥ g) ⬝ᵥ X) -
  2*(X ⬝ᵥ (D (A *ᵥ g) *ᵥ X)) + 2*m*(X ⬝ᵥ (A *ᵥ X))

def potentialBulk (A : Jet) (D : V →L[ℝ] Jet) (g : V) (H : V →L[ℝ] V) (m : ℝ) : ℝ :=
  4*(H (A *ᵥ g) ⬝ᵥ (A *ᵥ g)) + 2*(g ⬝ᵥ (D (A *ᵥ g) *ᵥ g)) - 2*m*(g ⬝ᵥ (A *ᵥ g))

private theorem total_length {A : Jet} {D : V →L[ℝ] Jet} {δ M : ℝ} (c : MatrixControl A D δ M)
    (small : δ ≤ 1) (z : V) : cartLength (A *ᵥ z) ≤ 2*cartLength z := by
  have t := len_add (A *ᵥ z-z) z
  rw [sub_add_cancel] at t
  have e := (c.perturb z).trans (mul_le_mul_of_nonneg_right small (len_nonneg z))
  linarith

private theorem hessian_error {A : Jet} {D : V →L[ℝ] Jet} {δ M K : ℝ} (c : MatrixControl A D δ M)
    (small : δ ≤ 1) (kp : 0 ≤ K) (H : V →L[ℝ] V) (hb : ∀ z, cartLength (H z) ≤ K*cartLength z) (z : V) :
    |H (A *ᵥ z) ⬝ᵥ (A *ᵥ z) - H z ⬝ᵥ z| ≤ 3*δ*K*(cartLength z)^2 := by
  let y := A *ᵥ z
  have eq : H y ⬝ᵥ y - H z ⬝ᵥ z = H (y-z) ⬝ᵥ y + H z ⬝ᵥ (y-z) := by
    rw [map_sub,sub_dotProduct,dotProduct_sub]; ring
  rw [eq]
  have h1 : |H (y-z) ⬝ᵥ y| ≤ K*(δ*cartLength z)*(2*cartLength z) :=
    (abs_dot_bound _ _).trans (mul_le_mul ((hb _).trans (mul_le_mul_of_nonneg_left (c.perturb z) kp))
      (total_length c small z) (len_nonneg _) (mul_nonneg kp (mul_nonneg c.delta (len_nonneg z))))
  have h2 : |H z ⬝ᵥ (y-z)| ≤ K*cartLength z*(δ*cartLength z) :=
    (abs_dot_bound _ _).trans (mul_le_mul (hb z) (c.perturb z) (len_nonneg _) (mul_nonneg kp (len_nonneg z)))
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

private theorem jacobian_error {A : Jet} {D : V →L[ℝ] Jet} {δ M : ℝ} (c : MatrixControl A D δ M)
    (small : δ ≤ 1) (u v w : V) :
    |(D (A *ᵥ u) *ᵥ v) ⬝ᵥ w| ≤ 2*M*cartLength u*cartLength v*cartLength w := by
  calc
    _ ≤ _ := abs_dot_bound _ _
    _ ≤ M * (2*cartLength u) * cartLength v * cartLength w := by
      apply mul_le_mul_of_nonneg_right _ (len_nonneg _)
      apply (c.jacobian _ _).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (total_length c small u) c.bound) (len_nonneg _)
    _ = _ := by ring

private theorem metric_error {A : Jet} {D : V →L[ℝ] Jet} {δ M : ℝ} (c : MatrixControl A D δ M)
    (z : V) : |z ⬝ᵥ (A *ᵥ z) - z ⬝ᵥ z| ≤ δ * (cartLength z)^2 := by
  rw [← dotProduct_sub]
  calc
    _ ≤ _ := abs_dot_bound _ _
    _ ≤ cartLength z * (δ*cartLength z) := mul_le_mul_of_nonneg_left (c.perturb z) (len_nonneg _)
    _ = _ := by ring

private theorem four_abs (a b c d : ℝ) :
    |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
  exact (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans (add_le_add_right (abs_add_le a b) _)) _)

/-- The two leading Rellich densities remain close to the flat densities,
retaining one derivative of the physical matrix. -/
theorem rellich_bulk_errors {A : Jet} {D : V →L[ℝ] Jet} {δ M K G μ m : ℝ} (c : MatrixControl A D δ M)
    (small : δ ≤ 1) (kp : 0 ≤ K) (g : V) (H : V →L[ℝ] V)
    (hb : ∀ z, cartLength (H z) ≤ K*cartLength z) (gb : cartLength g ≤ G) (mb : |m| ≤ μ) (X : V) :
    |gradientBulk A D g H m X - gradientBulk 1 0 g H m X| ≤
      (12*δ*K+12*M*G+2*μ*δ)*(cartLength X)^2 ∧
    |potentialBulk A D g H m - potentialBulk 1 0 g H m| ≤
      (12*δ*K+4*M*G+2*μ*δ)*(cartLength g)^2 := by
  have gm1 := (jacobian_error c small X g X).trans (show
      2*M*cartLength X*cartLength g*cartLength X ≤ 2*M*cartLength X*G*cartLength X from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gb
        (mul_nonneg (mul_nonneg (by norm_num) c.bound) (len_nonneg X))) (len_nonneg X))
  have gm2 := (jacobian_error c small g X X).trans (show
      2*M*cartLength g*cartLength X*cartLength X ≤ 2*M*G*cartLength X*cartLength X from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left gb (mul_nonneg (by norm_num) c.bound)) (len_nonneg X)) (len_nonneg X))
  have gmp := (jacobian_error c small g g g).trans (show
      2*M*cartLength g*cartLength g*cartLength g ≤ 2*M*G*cartLength g*cartLength g from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left gb (mul_nonneg (by norm_num) c.bound)) (len_nonneg g)) (len_nonneg g))
  have eMul (z : V) : |2*m*(z ⬝ᵥ (A*ᵥ z) - z ⬝ᵥ z)| ≤ 2*μ*(δ*cartLength z^2) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left mb (by norm_num)) (metric_error c z) (abs_nonneg _)
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans mb))
  constructor
  · let e := H (A *ᵥ X) ⬝ᵥ (A *ᵥ X) - H X ⬝ᵥ X
    let b := (D (A *ᵥ X) *ᵥ g) ⬝ᵥ X
    let d := (D (A *ᵥ g) *ᵥ X) ⬝ᵥ X
    let f := 2*m*(X ⬝ᵥ (A *ᵥ X)- X ⬝ᵥ X)
    have eq : gradientBulk A D g H m X - gradientBulk 1 0 g H m X = 4*e+4*b-2*d+f := by
      simp [gradientBulk,e,b,d,f,dotProduct_comm X (D (A *ᵥ g) *ᵥ X)]
      ring
    rw [eq]
    have h := four_abs (4*e) (4*b) (2*d) f
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4), abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    apply h.trans
    calc
      _ ≤ 4*(3*δ*K*cartLength X^2) + 4*(2*M*cartLength X*G*cartLength X) +
          2*(2*M*G*cartLength X*cartLength X) + 2*μ*(δ*cartLength X^2) := by
        exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hessian_error c small kp H hb X) (by norm_num))
          (mul_le_mul_of_nonneg_left gm1 (by norm_num))) (mul_le_mul_of_nonneg_left gm2 (by norm_num))) (eMul X)
      _ = _ := by ring
  · let e := H (A *ᵥ g) ⬝ᵥ (A *ᵥ g) - H g ⬝ᵥ g
    let b := (D (A *ᵥ g) *ᵥ g) ⬝ᵥ g
    let f := 2*m*(g ⬝ᵥ (A *ᵥ g)- g ⬝ᵥ g)
    have eq : potentialBulk A D g H m - potentialBulk 1 0 g H m = 4*e+2*b-f := by
      simp [potentialBulk,e,b,f,dotProduct_comm g (D (A *ᵥ g) *ᵥ g)]
      ring
    rw [eq]
    have h := (abs_sub (4*e+2*b) f).trans (add_le_add_right (abs_add_le (4*e) (2*b)) _)
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4), abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    apply h.trans
    calc
      _ ≤ 4*(3*δ*K*cartLength g^2) + 2*(2*M*G*cartLength g*cartLength g) + 2*μ*(δ*cartLength g^2) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hessian_error c small kp H hb g) (by norm_num))
          (mul_le_mul_of_nonneg_left gmp (by norm_num))) (eMul g)
      _ = _ := by ring

/-- Splits the already integrated physical bulk into the two quadratic forms
estimated above, and the one remaining mixed multiplier-derivative term. -/
theorem physical_bulk_split {A : V → Jet} {φ m v : Scalar} {x : V}
    (da : DifferentiableAt ℝ A x) (sym : (A x).IsSymm) (sf : ContDiffAt ℝ ∞ φ x) :
    let g := grad φ x
    let H := fderiv ℝ (grad φ) x
    let X := grad v x
    bulk A (flux A φ) (energy A φ) m v x =
      gradientBulk (A x) (fderiv ℝ A x) g H (m x) X +
      potentialBulk (A x) (fderiv ℝ A x) g H (m x) * (v x)^2 +
      2 * v x * fderiv ℝ (fun y => div (flux A φ) y + m y) x (A x *ᵥ X) := by
  intro g H X
  have dg : DifferentiableAt ℝ (grad φ) x := coordGradient.differentiableAt.comp x
    ((sf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have db : DifferentiableAt ℝ (flux A φ) x := by
    change DifferentiableAt ℝ (fun y => matrixAction (A y) (grad φ y)) x
    exact (matrixAction.differentiableAt.comp x da).clm_apply dg
  have fb (w : V) : fderiv ℝ (flux A φ) x w = A x *ᵥ H w + fderiv ℝ A x w *ᵥ g := by
    change fderiv ℝ (fun z => matrixAction (A z) (grad φ z)) x w = _
    rw [matrixAction.fderiv_of_bilinear da dg]
    rfl
  have fq (w : V) : fderiv ℝ (energy A φ) x w = 2*(H w ⬝ᵥ (A x *ᵥ g)) +
      g ⬝ᵥ (fderiv ℝ A x w *ᵥ g) := by
    have d := dot_d dg db w
    change fderiv ℝ (energy A φ) x w = H w ⬝ᵥ (A x*ᵥg) + g ⬝ᵥ (fderiv ℝ (flux A φ) x w) at d
    rw [d,fb,dotProduct_add,matrix_sym sym g (H w)]
    ring
  simp only [bulk,gradientBulk,potentialBulk,fb,fq,flux,energy,g,H,X,add_dotProduct]
  rw [dotProduct_comm (A x *ᵥ (fderiv ℝ (grad φ) x (A x *ᵥ grad v x))) (grad v x),
    matrix_sym sym (grad v x)]
  ring

/-- Dimensionful high-sector estimates for a general phase and multiplier
satisfying the radial scale bounds. Flat identities can be supplied separately. -/
theorem rellich_radial_scale_errors {A : Jet} {D : V →L[ℝ] Jet} {M r p m : ℝ}
    (control : MatrixControl A D (M*r) M) (small : M*r ≤ 1) (rp : 0 < r) (pp : 0 ≤ p)
    (g : V) (H : V →L[ℝ] V) (hb : ∀ z, cartLength (H z) ≤ (2*p/r^2) * cartLength z)
    (gb : cartLength g ≤ p/r) (mb : |m| ≤ 3*p/r^2) (X : V) :
    |gradientBulk A D g H m X - gradientBulk 1 0 g H m X| ≤ (48*M*r*p/r^2)*(cartLength X)^2 ∧
    |potentialBulk A D g H m - potentialBulk 1 0 g H m| ≤ 40*M*r*p^3/r^4 := by
  have e := rellich_bulk_errors control small (by positivity) g H hb gb mb X
  constructor
  · apply e.1.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      _ = 42*(M*p/r) := by field_simp; ring
      _ ≤ 48*(M*p/r) := mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (mul_nonneg control.bound pp) rp.le)
      _ = _ := by field_simp; ring
  · apply e.2.trans
    calc
      _ ≤ (12*(M*r)*(2*p/r^2)+4*M*(p/r)+2*(3*p/r^2)*(M*r))*(p/r)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_nonneg _) gb 2)
          (by have := control.bound; positivity)
      _ = 34*(M*p^3/r^3) := by field_simp; ring
      _ ≤ 40*(M*p^3/r^3) := mul_le_mul_of_nonneg_right (by norm_num)
        (div_nonneg (mul_nonneg control.bound (pow_nonneg pp _)) (pow_nonneg rp.le _))
      _ = _ := by field_simp; ring

/-- The multiplier adjustment used to prescribe div(A∇φ)+m changes no
other term of either quadratic form. -/
theorem rellich_multiplier_change (A : Jet) (D : V →L[ℝ] Jet) (g : V) (H : V →L[ℝ] V)
    (m m₀ : ℝ) (X : V) :
    gradientBulk A D g H m X - gradientBulk A D g H m₀ X = 2*(m-m₀)*(X ⬝ᵥ (A *ᵥ X)) ∧
    potentialBulk A D g H m - potentialBulk A D g H m₀ = -2*(m-m₀)*(g ⬝ᵥ (A *ᵥ g)) := by
  constructor <;> simp only [gradientBulk,potentialBulk] <;> ring

/-- Flat margins 2h leave margins h after paying the principal matrix
perturbation. This statement does not assume a bound on the mixed term. -/
theorem rellich_radial_lower {A : Jet} {D : V →L[ℝ] Jet} {M r p m h : ℝ}
    (control : MatrixControl A D (M*r) M) (small : M*r ≤ 1) (rp : 0 < r) (pp : 0 ≤ p)
    (g : V) (H : V →L[ℝ] V) (hb : ∀ z, cartLength (H z) ≤ (2*p/r^2) * cartLength z)
    (gb : cartLength g ≤ p/r) (mb : |m| ≤ 3*p/r^2) (X : V)
    (budget : 48*M*r*p ≤ h) (flatG : (2*h/r^2)*cartLength X^2 ≤ gradientBulk 1 0 g H m X)
    (flatV : 2*h*p^2/r^4 ≤ potentialBulk 1 0 g H m) :
    (h/r^2)*cartLength X^2 ≤ gradientBulk A D g H m X ∧ h*p^2/r^4 ≤ potentialBulk A D g H m := by
  have err := rellich_radial_scale_errors control small rp pp g H hb gb mb X
  have negG := (abs_le.mp err.1).1
  have negV := (abs_le.mp err.2).1
  have payG := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right budget (sq_nonneg r)) (sq_nonneg (cartLength X))
  have low : 40*M*r*p ≤ h := (show 40*M*r*p ≤ 48*M*r*p by
    have nn := mul_nonneg (mul_nonneg control.bound rp.le) pp; nlinarith only [nn]).trans budget
  have payV : 40*M*r*p^3/r^4 ≤ h*p^2/r^4 := by
    have mul := mul_le_mul_of_nonneg_right low (sq_nonneg p)
    apply div_le_div_of_nonneg_right _ (pow_nonneg rp.le _)
    nlinarith only [mul]
  rw [show (2*h/r^2)*cartLength X^2 = 2*((h/r^2)*cartLength X^2) by ring] at flatG
  rw [show 2*h*p^2/r^4 = 2*(h*p^2/r^4) by ring] at flatV
  constructor
  · linarith only [flatG, payG, negG]
  · linarith only [flatV, payV, negV]

#print axioms matrixControl_of_principal_scale
#print axioms rellich_bulk_errors
#print axioms physical_bulk_split
#print axioms rellich_radial_scale_errors
#print axioms rellich_multiplier_change
#print axioms rellich_radial_lower
end QSR.TokamakRellich
