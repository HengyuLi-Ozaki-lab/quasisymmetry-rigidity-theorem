import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cartesian values and first jets at a point. The first index of a jet is the
direction of differentiation. Mixed-partial symmetry for the flux is supplied
by the hypothesis that the differentiated cross product has zero curl. -/
namespace QSR.LocalJet

open Matrix Filter

abbrev V := Fin 3 → ℝ
abbrev Jet := Matrix (Fin 3) (Fin 3) ℝ

noncomputable section

def basisVec (i : Fin 3) : V := Pi.single i 1

def fieldJet (F : V → V) (x : V) : Jet := fun i => fderiv ℝ F x (basisVec i)

def grad (f : V → ℝ) (x : V) : V := fun i => fderiv ℝ f x (basisVec i)

def curl (d : Jet) : V :=
  ![d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

def crossJet (b u : V) (db du : Jet) : Jet :=
  fun i => db i ×₃ u + b ×₃ du i

def dotGrad (b u : V) (db du : Jet) : V :=
  fun i => db i ⬝ᵥ u + b ⬝ᵥ du i

def bracket (b u : V) (db du : Jet) : V :=
  u ᵥ* db - b ᵥ* du

def q3 (b u : V) (db du : Jet) : V :=
  curl db ×₃ u + dotGrad b u db du

def strain (du : Jet) : Jet := fun i j => (du i j + du j i) / 2

theorem curl_cross_identity (b u : V) (db du : Jet) :
    curl (crossJet b u db du) =
      bracket b u db du + du.trace • b - db.trace • u := by
  funext i
  fin_cases i <;>
    simp [curl, crossJet, bracket, Matrix.trace, Matrix.diag, Matrix.vecMul,
      dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

theorem q3_identity (b u : V) (db du : Jet) :
    q3 b u db du = bracket b u db du + (2 : ℝ) • ((strain du) *ᵥ b) := by
  funext i
  fin_cases i <;>
    simp [q3, curl, dotGrad, bracket, strain, Matrix.mulVec, Matrix.vecMul,
      cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem norm_transport_identity (b u : V) (db du : Jet) :
    2 * (b ⬝ᵥ (u ᵥ* db)) = b ⬝ᵥ (q3 b u db du) + b ⬝ᵥ (bracket b u db du) := by
  simp [q3, curl, dotGrad, bracket, Matrix.vecMul, cross_apply, dotProduct,
    Fin.sum_univ_three]
  ring

theorem strain_trace (du : Jet) : (strain du).trace = du.trace := by
  simp [strain, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

/-- The six standard local consequences of (E), (Q1)–(Q3) in first-jet form.
Here `g` is the gradient of the flux, and `hc` is curl applied to (Q2). -/
theorem strong_qs_jet (b u g : V) (db du : Jet)
    (hb : b ≠ 0) (hdb : db.trace = 0) (hdu : du.trace = 0)
    (hg : b ×₃ u = g) (hc : curl (crossJet b u db du) = 0)
    (hq : q3 b u db du = 0) :
    u ⬝ᵥ g = 0 ∧ bracket b u db du = 0 ∧ 2 * (b ⬝ᵥ (u ᵥ* db)) = 0 ∧
    (strain du) *ᵥ b = 0 ∧ (strain du).trace = 0 ∧ (strain du).det = 0 := by
  have hcomm : bracket b u db du = 0 := by
    simpa [curl_cross_identity, hdu, hdb] using hc
  have hker : (strain du) *ᵥ b = 0 := by
    rw [q3_identity, hcomm, zero_add] at hq
    exact (smul_eq_zero.mp hq).resolve_left (by norm_num)
  exact ⟨hg ▸ dot_cross_self b u, hcomm,
    by rw [norm_transport_identity, hq, hcomm]; simp,
    hker, (strain_trace du).trans hdu, Matrix.exists_mulVec_eq_zero_iff.mp ⟨b, hb, hker⟩⟩

/-- Values and derivatives of the shear `B=e₃`, `u=y e₁`. -/
def shearJet : Jet := ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]]

theorem shear_test (y : ℝ) :
    let b : V := ![0, 0, 1]
    let u : V := ![y, 0, 0]
    (b ×₃ u = ![0, y, 0]) ∧ (shearJet.trace = 0) ∧
    (curl (crossJet b u 0 shearJet) = 0) ∧ (q3 b u 0 shearJet = 0) ∧
    ((strain shearJet) 0 1 = 1 / 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [cross_apply]
  · norm_num [shearJet, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    rfl
  · funext i
    fin_cases i <;> simp [curl, crossJet, shearJet, cross_apply]
  · funext i
    fin_cases i <;> simp [q3, curl, dotGrad, shearJet, dotProduct, cross_apply,
      Fin.sum_univ_three]
  · norm_num [strain, shearJet]

def crossCLM : V →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct)

private def dotLM : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dotProduct
    (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => dotProduct_add _ _ _) (fun _ _ _ => dotProduct_smul _ _ _)

def dotCLM : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp dotLM)

theorem fieldJet_cross {B U : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hU : DifferentiableAt ℝ U x) :
    fieldJet (fun y => B y ×₃ U y) x =
      crossJet (B x) (U x) (fieldJet B x) (fieldJet U x) := by
  funext i
  change fderiv ℝ (fun y => crossCLM (B y) (U y)) x (basisVec i) = _
  rw [crossCLM.fderiv_of_bilinear hB hU]
  exact add_comm _ _

theorem grad_dot {B U : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hU : DifferentiableAt ℝ U x) :
    grad (fun y => B y ⬝ᵥ U y) x =
      dotGrad (B x) (U x) (fieldJet B x) (fieldJet U x) := by
  funext i
  change fderiv ℝ (fun y => dotCLM (B y) (U y)) x (basisVec i) = _
  rw [dotCLM.fderiv_of_bilinear hB hU]
  exact add_comm _ _

private theorem reconstruct (v : V) : ∑ i, v i • basisVec i = v := by
  funext j
  simp [basisVec, Finset.sum_apply, Pi.single_apply]

theorem eval_grad (f : V → ℝ) (x v : V) :
    v ⬝ᵥ grad f x = fderiv ℝ f x v := by
  calc
    _ = fderiv ℝ f x (∑ i, v i • basisVec i) := by
      simp [dotProduct, grad, map_sum]
    _ = _ := by rw [reconstruct]

theorem eval_fieldJet (B : V → V) (x v : V) :
    v ᵥ* fieldJet B x = fderiv ℝ B x v := by
  calc
    _ = fderiv ℝ B x (∑ i, v i • basisVec i) := by
      funext j
      simp [Matrix.vecMul, dotProduct, fieldJet, map_sum, Finset.sum_apply]
    _ = _ := by rw [reconstruct]

theorem eval_strength {B : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (v : V) :
    fderiv ℝ (fun y => B y ⬝ᵥ B y) x v = 2 * (B x ⬝ᵥ (v ᵥ* fieldJet B x)) := by
  change fderiv ℝ (fun y => dotCLM (B y) (B y)) x v = _
  rw [dotCLM.fderiv_of_bilinear hB hB, eval_fieldJet]
  change B x ⬝ᵥ fderiv ℝ B x v + fderiv ℝ B x v ⬝ᵥ B x = _
  rw [dotProduct_comm (fderiv ℝ B x v) (B x), two_mul]

def coordGradient : (V →L[ℝ] ℝ) →L[ℝ] V :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (basisVec i)

theorem curl_grad {ψ : V → ℝ} {x : V} (hψ : ContDiffAt ℝ 2 ψ x) :
    curl (fieldJet (grad ψ) x) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hs := hψ.isSymmSndFDerivAt (by simp)
  have he (i j : Fin 3) : fieldJet (grad ψ) x i j =
      fderiv ℝ (fderiv ℝ ψ) x (basisVec i) (basisVec j) := by
    change fderiv ℝ (coordGradient ∘ fderiv ℝ ψ) x (basisVec i) j = _
    rw [(coordGradient.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  funext i
  fin_cases i <;> simp [curl, he, hs (basisVec 1) (basisVec 2),
    hs (basisVec 2) (basisVec 0), hs (basisVec 0) (basisVec 1)]

/-- Local field theorem. All operators are genuine derivatives of functions in Cartesian
coordinates. (Q2) is required on a neighbourhood because its curl is taken. -/
theorem strong_qs_field {B U : V → V} {ψ : V → ℝ} {x : V}
    (hB : DifferentiableAt ℝ B x) (hU : DifferentiableAt ℝ U x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hn : B x ≠ 0) (hdB : (fieldJet B x).trace = 0) (hdU : (fieldJet U x).trace = 0)
    (h2 : (fun y => B y ×₃ U y) =ᶠ[nhds x] grad ψ)
    (h3 : curl (fieldJet B x) ×₃ U x + grad (fun y => B y ⬝ᵥ U y) x = 0) :
    fderiv ℝ ψ x (U x) = 0 ∧ fderiv ℝ B x (U x) - fderiv ℝ U x (B x) = 0 ∧
    fderiv ℝ (fun y => B y ⬝ᵥ B y) x (U x) = 0 ∧ (strain (fieldJet U x)) *ᵥ B x = 0 ∧
    (strain (fieldJet U x)).trace = 0 ∧ (strain (fieldJet U x)).det = 0 := by
  have hc : curl (crossJet (B x) (U x) (fieldJet B x) (fieldJet U x)) = 0 := by
    rw [← fieldJet_cross hB hU]
    have h : fieldJet (fun y => B y ×₃ U y) x = fieldJet (grad ψ) x := by
      unfold fieldJet
      rw [h2.fderiv_eq]
    rw [h, curl_grad hψ]
  have hq : q3 (B x) (U x) (fieldJet B x) (fieldJet U x) = 0 := by
    simpa [q3, ← grad_dot hB hU] using h3
  simpa only [eval_grad, bracket, eval_fieldJet, eval_strength hB] using
    strong_qs_jet _ _ _ _ _ hn hdB hdU h2.eq_of_nhds hc hq

#print axioms curl_cross_identity
#print axioms q3_identity
#print axioms norm_transport_identity
#print axioms strain_trace
#print axioms strong_qs_jet
#print axioms shear_test
#print axioms fieldJet_cross
#print axioms grad_dot
#print axioms eval_grad
#print axioms eval_fieldJet
#print axioms curl_grad
#print axioms strong_qs_field
#check @strong_qs_field
#check @strong_qs_jet

end
end QSR.LocalJet
