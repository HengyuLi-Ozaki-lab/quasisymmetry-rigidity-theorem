import QSR.TokamakOrbitLabels
import QSR.TokamakObservedLinearization

/-! The change between true time and magnetic labels on one side and lifted
azimuth and physical normal coordinates on the other. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination Set Filter Function
open scoped Topology ContDiff

def tokamakToCylinder (s : ℝ) (δ : Plane → ℝ) (P : Plane → Plane) (q : Cyl) : Cyl :=
  (s*q.1 + δ q.2,P q.2)

def tokamakToLabels (s : ℝ) (δ : Plane → ℝ) (S : Plane → Plane) (q : Cyl) : Cyl :=
  ((q.1 - δ (S q.2))/s,S q.2)

/-- The angular shear and the transverse inverse both contribute to the true
parameter differential, whose columns do not depend on the angle. -/
theorem tokamak_toLabels_fderiv {s : ℝ} {δ : Plane → ℝ} {S : Plane → Plane} {q : Cyl}
    (hs : DifferentiableAt ℝ S q.2) (hd : DifferentiableAt ℝ δ (S q.2)) (v : Cyl) :
    fderiv ℝ (tokamakToLabels s δ S) q v =
      ((v.1 - fderiv ℝ δ (S q.2) (fderiv ℝ S q.2 v.2))/s, fderiv ℝ S q.2 v.2) := by
  have dS := hs.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ))
  have angle := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub (hd.hasFDerivAt.comp q dS)
  have h := (angle.const_smul s⁻¹).prodMk dS
  have same : tokamakToLabels s δ S = fun x : Cyl => (s⁻¹ • (x.1-δ (S x.2)),S x.2) := by
    funext x
    simp only [tokamakToLabels,div_eq_inv_mul,smul_eq_mul]
  rw [same]
  have eqn := DFunLike.congr_fun h.fderiv v
  change _ = (s⁻¹ * (v.1 - _),_) at eqn
  simpa only [div_eq_inv_mul] using eqn

theorem tokamak_toCylinder_fderiv {s : ℝ} {δ : Plane → ℝ} {P : Plane → Plane} {q : Cyl}
    (hp : DifferentiableAt ℝ P q.2) (hd : DifferentiableAt ℝ δ q.2) (v : Cyl) :
    fderiv ℝ (tokamakToCylinder s δ P) q v =
      (s*v.1 + fderiv ℝ δ q.2 v.2, fderiv ℝ P q.2 v.2) := by
  have ss := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have ang := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_smul s).add (hd.hasFDerivAt.comp q ss)
  exact DFunLike.congr_fun (ang.prodMk (hp.hasFDerivAt.comp q ss)).fderiv v

theorem tokamak_toLabels_smooth {s : ℝ} {δ : Plane → ℝ} {S : Plane → Plane} {q : Cyl}
    (hs : ContDiffAt ℝ ∞ S q.2) (hd : ContDiffAt ℝ ∞ δ (S q.2)) :
    ContDiffAt ℝ ∞ (tokamakToLabels s δ S) q :=
  ((contDiffAt_fst.sub (hd.comp q (hs.comp q contDiffAt_snd))).div_const _).prodMk
    (hs.comp q contDiffAt_snd)

theorem tokamak_toCylinder_smooth {s : ℝ} {δ : Plane → ℝ} {P : Plane → Plane} {q : Cyl}
    (hp : ContDiffAt ℝ ∞ P q.2) (hd : ContDiffAt ℝ ∞ δ q.2) :
    ContDiffAt ℝ ∞ (tokamakToCylinder s δ P) q :=
  ((contDiffAt_const.mul contDiffAt_fst).add (hd.comp q contDiffAt_snd)).prodMk (hp.comp q contDiffAt_snd)

theorem tokamak_relabel_inverse {s : ℝ} (sn : s ≠ 0) (δ : Plane → ℝ)
    {P S : Plane → Plane} (q : Cyl) :
    (S (P q.2) = q.2 → tokamakToLabels s δ S (tokamakToCylinder s δ P q) = q) ∧
    (P (S q.2) = q.2 → tokamakToCylinder s δ P (tokamakToLabels s δ S q) = q) := by
  constructor <;> intro h
  · apply Prod.ext
    · change (s*q.1+δ q.2-δ (S (P q.2)))/s=q.1
      rw [h,add_sub_cancel_right,mul_div_cancel_left₀ _ sn]
    · exact h
  · apply Prod.ext
    · change s*((q.1-δ (S q.2))/s)+δ (S q.2)=q.1
      field_simp
    · exact h

/-- Contravariant magnetic velocity pulled from the original section.  Its
angular component includes both the clock speed and the section phase shear. -/
def tokamakLiftVelocity (s : ℝ) (δ : Plane → ℝ) (P S : Plane → Plane)
    (b₀ : Plane → Cyl) (p : Plane) : Cyl :=
  let w := S p
  (s*(b₀ w).1 + fderiv ℝ δ w (b₀ w).2,fderiv ℝ P w (b₀ w).2)

theorem tokamak_lift_velocity_push {s : ℝ} (sn : s ≠ 0) {δ : Plane → ℝ} {P S : Plane → Plane}
    (b₀ : Plane → Cyl) {p : Plane} (sp : DifferentiableAt ℝ S p)
    (pp : DifferentiableAt ℝ P (S p)) (dp : DifferentiableAt ℝ δ (S p))
    (inv : S ∘ P =ᶠ[𝓝 (S p)] id) (fixp : P (S p) = p) (φ : ℝ) :
    fderiv ℝ (tokamakToLabels s δ S) (φ,p) (tokamakLiftVelocity s δ P S b₀ p) = b₀ (S p) := by
  have is := (show DifferentiableAt ℝ S (P (S p)) from fixp.symm ▸ sp)
  have e := ((is.hasFDerivAt.comp (S p) pp.hasFDerivAt).congr_of_eventuallyEq inv.symm).unique (hasFDerivAt_id (S p))
  have back := DFunLike.congr_fun e (b₀ (S p)).2
  change fderiv ℝ S (P (S p)) (fderiv ℝ P (S p) (b₀ (S p)).2) = (b₀ (S p)).2 at back
  rw [fixp] at back
  rw [tokamak_toLabels_fderiv sp dp]
  change ((s*(b₀ (S p)).1 + _ - fderiv ℝ δ (S p) (fderiv ℝ S p (fderiv ℝ P (S p) (b₀ (S p)).2)))/s,
    fderiv ℝ S p (fderiv ℝ P (S p) (b₀ (S p)).2)) = b₀ (S p)
  rw [back,add_sub_cancel_right,mul_div_cancel_left₀ _ sn]

#print axioms tokamak_toLabels_fderiv
#print axioms tokamak_toCylinder_fderiv
#print axioms tokamak_toLabels_smooth
#print axioms tokamak_toCylinder_smooth
#print axioms tokamak_relabel_inverse
#print axioms tokamak_lift_velocity_push
end QSR.Target
