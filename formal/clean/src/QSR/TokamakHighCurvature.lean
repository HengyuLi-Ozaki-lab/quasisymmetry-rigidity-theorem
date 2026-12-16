import QSR.TokamakRellichMultiplier
import QSR.TokamakRellichPerturbation

/-! Coercive high-curvature density for the actual anisotropic outer
factor with the compensated multiplier. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Matrix Filter Set
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private abs_dot_bound from QSR.TokamakSmoothSymbol
open private total_length len_add len_sq len_nonneg from QSR.TokamakRellichPerturbation

private theorem basis_length (i : Fin 3) : cartLength (basisVec i) = 1 := by
  simp [cartLength,basisVec]

private theorem trace_error {A : V → Jet} {φ : Scalar} {x : V} {δ M K G : ℝ}
    (control : MatrixControl (A x) (fderiv ℝ A x) δ M) (da : DifferentiableAt ℝ A x)
    (sym : (A x).IsSymm) (hf : ContDiffAt ℝ ∞ φ x)
    (hb : ∀ z, cartLength (fderiv ℝ (grad φ) x z) ≤ K*cartLength z) (gb : cartLength (grad φ x) ≤ G) :
    |div (flux A φ) x - div (grad φ) x| ≤ 3*(δ*K+M*G) := by
  let H := fderiv ℝ (grad φ) x
  let D := fderiv ℝ A x
  let g := grad φ x
  have de := (real_weight_coefficients da sym hf).1
  have one (i : Fin 3) :
      |fderiv ℝ (flux A φ) x (basisVec i) i-H (basisVec i) i| ≤ δ*K+M*G := by
    let u := basisVec i
    let defect := (A x *ᵥ H u-H u)+(D u *ᵥ g)
    have eq : fderiv ℝ (flux A φ) x u i-H u i = defect i := by
      rw [de]
      change (A x *ᵥ H u) i + (D u *ᵥ g) i-H u i = ((A x *ᵥ H u) i-H u i)+(D u *ᵥ g) i
      ring
    change |fderiv ℝ (flux A φ) x u i-H u i| ≤ _
    rw [eq]
    have ui : cartLength u = 1 := basis_length _
    have um : |defect i| ≤ cartLength defect := by
      have s := abs_dot_bound (basisVec i) defect
      rw [basis_length,one_mul] at s
      simpa only [basisVec,single_dotProduct,one_mul] using s
    have a := (control.perturb (H u)).trans (mul_le_mul_of_nonneg_left (hb u) control.delta)
    have b := (control.jacobian u g).trans (mul_le_mul_of_nonneg_left gb (mul_nonneg control.bound (len_nonneg _)))
    rw [ui,mul_one] at a b
    exact um.trans ((len_add _ _).trans (add_le_add a b))
  change |(∑ i : Fin 3, fderiv ℝ (flux A φ) x (basisVec i) i) - ∑ i : Fin 3, H (basisVec i) i| ≤ _
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)).trans_eq (by simp; ring))

theorem radial_weight_data (L k : ℝ) (o x : V) (hr : 0 < cartLength (x-o))
    (hh : 0 ≤ k*cartLength (x-o)) (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) :
    let r := cartLength (x-o)
    let p := L-k*r
    cartLength (grad (radialPhase L k o) x) = p/r ∧
    ∀ w, cartLength (fderiv ℝ (grad (radialPhase L k o)) x w) ≤ (2*p/r^2)*cartLength w := by
  intro r p
  obtain ⟨unit,grad,H⟩ := radial_phase_normalized L k o x hr
  let n := r⁻¹ • (x-o)
  have pos : 0 ≤ p := hh.trans cap
  have nn : cartLength n = 1 := by
    change Real.sqrt (n ⬝ᵥ n) = 1
    have e : n ⬝ᵥ n = 1 := unit
    rw [e,Real.sqrt_one]
  constructor
  · change cartLength _ = p/r
    rw [grad,cart_length_smul]
    change |(-p/r)| * cartLength n = _
    rw [nn,mul_one,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos) hr.le)]
    ring
  intro w
  rw [H w,cart_length_smul,abs_of_nonneg (sq_nonneg _)]
  have b := mul_le_mul_of_nonneg_left (radial_hessian_bound unit pos hh cap w) (sq_nonneg r⁻¹)
  exact b.trans_eq (by ring)

theorem adapted_multiplier_bound {A : V → Jet} {L k : ℝ} {o x : V} {M : ℝ}
    (hr : 0 < cartLength (x-o)) (hh : 0 ≤ k*cartLength (x-o))
    (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) (da : DifferentiableAt ℝ A x)
    (sym : (A x).IsSymm) (control : MatrixControl (A x) (fderiv ℝ A x) (M*cartLength (x-o)) M) :
    let r := cartLength (x-o)
    let h := k*r
    let p := L-h
    |adaptedMultiplier A L k o x-(2*p+h)/r^2| ≤ 9*M*p/r := by
  intro r h p
  obtain ⟨g,H⟩ := radial_weight_data L k o x hr hh cap
  have d := trace_error control da sym (radial_phase_smooth L k o x hr) H g.le
  rw [adapted_multiplier_shift A L k o x hr,abs_sub_comm]
  apply d.trans_eq
  change 3*(M*r*(2*p/r^2)+M*(p/r)) = _
  field_simp [show r ≠ 0 from hr.ne']; ring

#print axioms radial_weight_data
#print axioms adapted_multiplier_bound
end QSR.TokamakRellich
