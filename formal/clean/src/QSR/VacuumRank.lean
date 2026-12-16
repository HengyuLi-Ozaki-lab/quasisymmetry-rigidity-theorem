import QSR.FluxTransport
import QSR.Rotation

noncomputable section
namespace QSR.VacuumRank

open QSR.LocalJet QSR.Target QSR.FluxTransport Matrix Set Filter
open scoped Topology

def numerator (B : Field) (x : V) := grad (strength B) x ×₃ grad (alongB B) x
def delta (B : Field) (x : V) := B x ⬝ᵥ numerator B x
def candidate (B : Field) (x : V) := (delta B x)⁻¹ • numerator B x

private theorem grad_diff {f : Scalar} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (grad f) x :=
  coordGradient.differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)

theorem dir_zero (B : Field) (x : V) :
    fderiv ℝ (strength B) x (candidate B x) = 0 ∧
    fderiv ℝ (alongB B) x (candidate B x) = 0 := by
  constructor <;> rw [← eval_grad, dotProduct_comm] <;>
    simp [candidate, numerator, dotProduct_smul]

theorem div_smul {d : Scalar} {U : Field} {x : V}
    (hd : DifferentiableAt ℝ d x) (hu : DifferentiableAt ℝ U x) :
    (fieldJet (fun y => d y • U y) x).trace =
      fderiv ℝ d x (U x) + d x * (fieldJet U x).trace := by
  rw [← eval_grad]
  simp [Matrix.trace, Matrix.diag, fieldJet, grad, fderiv_smul hd hu, dotProduct,
    Fin.sum_univ_three]
  ring

theorem commutator_scalar {B U : Field} {f : Scalar} {x : V}
    (hb : DifferentiableAt ℝ B x) (hu : DifferentiableAt ℝ U x) (hf : ContDiffAt ℝ 2 f x)
    (hz : (fun y => fderiv ℝ f y (U y)) =ᶠ[𝓝 x] fun _ => 0) :
    fderiv ℝ f x (fderiv ℝ B x (U x) - fderiv ℝ U x (B x)) =
      fderiv ℝ (fun y => fderiv ℝ f y (B y)) x (U x) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have h := DFunLike.congr_fun (hz.fderiv_eq (𝕜 := ℝ)) (B x)
  rw [fderiv_clm_apply hd hu, fderiv_const] at h
  change fderiv ℝ f x (fderiv ℝ U x (B x)) + fderiv ℝ (fderiv ℝ f) x (B x) (U x) = 0 at h
  rw [map_sub, fderiv_clm_apply hd hb]
  change _ = fderiv ℝ f x (fderiv ℝ B x (U x)) + fderiv ℝ (fderiv ℝ f) x (U x) (B x)
  rw [hf.isSymmSndFDerivAt (by simp) (U x) (B x)]
  linarith

theorem separates {b p q z : V} (hr : b ⬝ᵥ (p ×₃ q) ≠ 0)
    (hb : b ⬝ᵥ z = 0) (hp : p ⬝ᵥ z = 0) (hq : q ⬝ᵥ z = 0) : z = 0 := by
  by_contra hn
  apply hr
  rw [triple_product_eq_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨z, hn, ?_⟩
  funext i
  fin_cases i <;> simp [Matrix.mulVec, hb, hp, hq]

/-- Pairing the normalized bracket with B leaves exactly the current term. -/
theorem normalized_bracket_pairing {B U : Field} {x : V}
    (hb : DifferentiableAt ℝ B x) (hu : DifferentiableAt ℝ U x)
    (norm : (fun y => B y ⬝ᵥ U y) =ᶠ[𝓝 x] fun _ => 1)
    (strengthZero : fderiv ℝ (strength B) x (U x) = 0) :
    B x ⬝ᵥ (fderiv ℝ B x (U x) - fderiv ℝ U x (B x)) =
      -(B x ⬝ᵥ (curl (fieldJet B x) ×₃ U x)) := by
  have hgrad : grad (fun y => B y ⬝ᵥ U y) x = 0 := by
    funext i
    simp [grad, norm.fderiv_eq]
  have hq3 : q3 (B x) (U x) (fieldJet B x) (fieldJet U x) = curl (fieldJet B x) ×₃ U x := by
    simp [q3, ← grad_dot hb hu, hgrad]
  have h := norm_transport_identity (B x) (U x) (fieldJet B x) (fieldJet U x)
  rw [← eval_strength hb, hq3] at h
  change fderiv ℝ (strength B) x (U x) = _ at h
  rw [strengthZero] at h
  simp only [bracket, eval_fieldJet] at h
  linarith only [h]

/-- Full-rank reconstruction without a vacuum assumption. The two scalar
obstructions to commutation are the magnetic derivative of g along Y and
the current pairing from the Euclidean force. -/
theorem field_rank_tests {B : Field} {x : V} (hB : ContDiffAt ℝ 3 B x)
    (hr : delta B x ≠ 0) :
    ((fieldJet (candidate B) x).trace = 0 ↔ fderiv ℝ (delta B) x (candidate B x) = 0) ∧
    (fderiv ℝ B x (candidate B x) = fderiv ℝ (candidate B) x (B x) ↔
      B x ⬝ᵥ (curl (fieldJet B x) ×₃ candidate B x) = 0 ∧
      fderiv ℝ (fun y => fderiv ℝ (alongB B) y (B y)) x (candidate B x) = 0) := by
  let U := candidate B
  have hb := hB.differentiableAt (by norm_num)
  have hh : ContDiffAt ℝ 3 (strength B) x := ContDiffAt.sum (s := Finset.univ)
    fun i _ => (contDiffAt_pi.mp hB i).mul (contDiffAt_pi.mp hB i)
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by decide
  have hh2 : ContDiffAt ℝ 2 (strength B) x := hh.of_le h23
  have hg : ContDiffAt ℝ 2 (alongB B) x :=
    (hh.fderiv_right (m := 2) (by norm_num)).clm_apply (hB.of_le h23)
  have hp := grad_diff hh2
  have hq := grad_diff hg
  have hn : DifferentiableAt ℝ (numerator B) x :=
    (crossCLM.hasFDerivAt_of_bilinear hp.hasFDerivAt hq.hasFDerivAt).differentiableAt
  have hd : DifferentiableAt ℝ (delta B) x :=
    (dotCLM.hasFDerivAt_of_bilinear hb.hasFDerivAt hn.hasFDerivAt).differentiableAt
  have hu : DifferentiableAt ℝ U x := (hd.inv hr).smul hn
  have hne := hd.continuousAt.eventually_ne hr
  have hvN : (fun y => delta B y • U y) =ᶠ[𝓝 x] numerator B :=
    hne.mono fun y hy => by simp [U, candidate, smul_smul, hy]
  have hvβ : (fun y => B y ⬝ᵥ U y) =ᶠ[𝓝 x] fun _ => 1 := hne.mono fun y hy => by
    change B y ⬝ᵥ ((delta B y)⁻¹ • numerator B y) = 1
    rw [dotProduct_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hy
  have hdiv : (fieldJet (fun y => delta B y • U y) x).trace = 0 := by
    have he : fieldJet (fun y => delta B y • U y) x = fieldJet (numerator B) x := by
      unfold fieldJet
      rw [hvN.fderiv_eq]
    rw [he]
    change (fieldJet (fun y => grad (strength B) y ×₃ grad (alongB B) y) x).trace = 0
    rw [fieldJet_cross hp hq, QSR.Rotation.div_cross_jet, curl_grad hh2, curl_grad hg]
    simp
  rw [div_smul hd hu] at hdiv
  constructor
  · change (fieldJet U x).trace = 0 ↔ _
    constructor
    · intro h
      simpa [h] using hdiv
    · intro h
      exact (mul_eq_zero.mp (by simpa [show fderiv ℝ (delta B) x (U x) = 0 from h] using hdiv)).resolve_left hr
  let Z := fderiv ℝ B x (U x) - fderiv ℝ U x (B x)
  have hβ : B x ⬝ᵥ Z = -(B x ⬝ᵥ (curl (fieldJet B x) ×₃ U x)) :=
    normalized_bracket_pairing hb hu hvβ (dir_zero B x).1
  have hdh : fderiv ℝ (strength B) x Z = 0 :=
    (commutator_scalar hb hu hh2 (Eventually.of_forall fun y => (dir_zero B y).1)).trans (dir_zero B x).2
  have hdg : fderiv ℝ (alongB B) x Z = fderiv ℝ (fun y => fderiv ℝ (alongB B) y (B y)) x (U x) :=
    commutator_scalar hb hu hg (Eventually.of_forall fun y => (dir_zero B y).2)
  rw [← hdg]
  constructor
  · intro he
    have hz : Z = 0 := sub_eq_zero.mpr he
    rw [hz, dotProduct_zero] at hβ
    exact ⟨neg_eq_zero.mp hβ.symm, by simp [hz]⟩
  · rintro ⟨hcurrent, he⟩
    apply sub_eq_zero.mp
    apply separates hr (hβ.trans (by rw [hcurrent, neg_zero]))
    · exact (dotProduct_comm _ _).trans ((eval_grad _ _ _).trans hdh)
    · exact (dotProduct_comm _ _).trans ((eval_grad _ _ _).trans he)

/-- On the full-rank set of a C³ field, the two scalar tests are equivalent
to divergence and commutation for the explicit normalized candidate.
Only the pointwise vacuum equation curl B=0 enters. -/
theorem vacuum_rank_tests {B : Field} {x : V} (hB : ContDiffAt ℝ 3 B x)
    (hvac : curl (fieldJet B x) = 0) (hr : delta B x ≠ 0) :
    ((fieldJet (candidate B) x).trace = 0 ↔ fderiv ℝ (delta B) x (candidate B x) = 0) ∧
    (fderiv ℝ B x (candidate B x) = fderiv ℝ (candidate B) x (B x) ↔
      fderiv ℝ (fun y => fderiv ℝ (alongB B) y (B y)) x (candidate B x) = 0) := by
  simpa [hvac] using field_rank_tests hB hr

#print axioms field_rank_tests
#print axioms vacuum_rank_tests

end QSR.VacuumRank
