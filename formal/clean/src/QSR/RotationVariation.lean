import QSR.Current
import QSR.RotationCurrent
import QSR.FluxTransport

/-! Pressure variation for an actual equilibrium under an infinitesimal Euclidean rotation.
The profile differential is used at a single point. -/
noncomputable section
namespace QSR.RotationVariation

open QSR.LocalJet QSR.Target QSR.Rotation QSR.FluxTransport Matrix Filter Set
open scoped ContDiff Topology

def act (X : Field) (f : Scalar) (x : V) : ℝ := fderiv ℝ f x (X x)

def variation (X B : Field) (x : V) : V :=
  fderiv ℝ B x (X x) - fderiv ℝ X x (B x)

def corrected (X B : Field) (p : Scalar) (x : V) : V :=
  variation X B x + (act X p x / strength B x) • B x

def scalarVariation (X B : Field) (p : Scalar) (x : V) : ℝ :=
  act X (strength B) x + 2 * act X p x

def denominator (ph pg g h : ℝ) : ℝ := 1 + 2 * ph + pg * g / h

private theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

private theorem strength_smooth {B : Field} {x : V} (hb : ContDiffAt ℝ 2 B x) :
    ContDiffAt ℝ 2 (strength B) x :=
  ContDiffAt.sum (s := Finset.univ) fun i _ => (contDiffAt_pi.mp hb i).mul (contDiffAt_pi.mp hb i)

private theorem rot_deriv (a o x : V) : HasFDerivAt (K a o) (crossCLM a) x :=
  (crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)

private theorem act_diff {X : Field} {f : Scalar} {x : V}
    (hX : DifferentiableAt ℝ X x) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (act X f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply hX

theorem commutator {X B : Field} {f : Scalar} {x : V}
    (hX : DifferentiableAt ℝ X x) (hB : DifferentiableAt ℝ B x) (hf : ContDiffAt ℝ 2 f x) :
    act X (act B f) x = act (variation X B) f x + act B (act X f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  unfold act variation
  rw [fderiv_clm_apply hd hB, fderiv_clm_apply hd hX, map_sub]
  change fderiv ℝ f x (fderiv ℝ B x (X x)) + fderiv ℝ (fderiv ℝ f) x (X x) (B x) =
    _ + (fderiv ℝ f x (fderiv ℝ X x (B x)) + fderiv ℝ (fderiv ℝ f) x (B x) (X x))
  rw [hf.isSymmSndFDerivAt (by simp) (X x) (B x)]
  ring

private theorem pressure_along {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) : act B p x = 0 := by
  rw [act, ← eval_grad, ← he.force x hx]
  exact dot_cross_self _ _

private theorem corrected_act (X B : Field) (p f : Scalar) (x : V) :
    act (corrected X B p) f x =
      act (variation X B) f x + (act X p x / strength B x) * act B f x := by
  simp only [act, corrected, map_add, map_smul, smul_eq_mul]

private theorem corrected_pressure {Ω : Set V} {B X : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (hX : DifferentiableAt ℝ X x) :
    act B (act X p) x = -act (corrected X B p) p x := by
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).of_le two_le_infty
  have hz : act B p =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ho.isOpen.mem_nhds hx] with y hy using pressure_along he hy
  have hc := commutator hX hb hp
  have hz' : act X (act B p) x = 0 := by
    change fderiv ℝ (act B p) x (X x) = 0
    rw [hz.fderiv_eq, fderiv_const]
    rfl
  rw [hz'] at hc
  rw [corrected_act, pressure_along he hx, mul_zero, add_zero]
  linarith

/-- For a Euclidean rotation, the scalar s equals twice the contraction of B with U. -/
theorem scalar_eq_dot {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) (a o : V) :
    scalarVariation (K a o) B p x = 2 * (B x ⬝ᵥ corrected (K a o) B p x) := by
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  have ht : act (K a o) (strength B) x = 2 * (B x ⬝ᵥ fderiv ℝ B x (K a o x)) := by
    change fderiv ℝ (fun y => B y ⬝ᵥ B y) x (K a o x) = _
    rw [eval_strength hb, eval_fieldJet]
  have hk : fderiv ℝ (K a o) x (B x) = a ×₃ B x := by rw [(rot_deriv a o x).fderiv]; rfl
  rw [scalarVariation, ht, corrected, dotProduct_add, variation, dotProduct_sub, hk,
      dot_cross_self, sub_zero, dotProduct_smul, smul_eq_mul]
  change _ = 2 * (_ + act (K a o) p x / strength B x * strength B x)
  rw [div_mul_cancel₀ _ hn]
  ring

/-- A differentiable profile on an actual neighborhood supplies the two coefficients
used by the pressure elimination identity via the Fréchet chain rule. -/
theorem profile_differential {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) (P : ℝ × ℝ → ℝ)
    (hP : DifferentiableAt ℝ P (strength B x, alongB B x))
    (heq : p =ᶠ[𝓝 x] fun z => P (strength B z, alongB B z)) :
    let dP := fderiv ℝ P (strength B x, alongB B x)
    fderiv ℝ p x = dP (1, 0) • fderiv ℝ (strength B) x +
      dP (0, 1) • fderiv ℝ (alongB B) x := by
  dsimp only
  let dP := fderiv ℝ P (strength B x, alongB B x)
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).of_le two_le_infty
  have hh := strength_smooth hb
  have hg : DifferentiableAt ℝ (alongB B) x := act_diff (hb.differentiableAt one_le_two) hh
  have hchain := hP.hasFDerivAt.comp x
    ((hh.differentiableAt one_le_two).hasFDerivAt.prodMk hg.hasFDerivAt)
  rw [heq.fderiv_eq, show (fun z => P (strength B z, alongB B z)) =
    P ∘ (fun z => (strength B z, alongB B z)) from rfl, hchain.fderiv]
  ext v
  let m := fderiv ℝ (strength B) x v
  let n := fderiv ℝ (alongB B) x v
  change dP (m, n) = dP (1, 0) * m + dP (0, 1) * n
  have split : (m, n) = m • ((1, 0) : ℝ × ℝ) + n • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Pressure elimination in original fields. ph and pg are the two coefficients of dp in
dh,dg, supplied as the local profile differential. The identity is valid even when d=0. -/
theorem pressure_elimination {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (a o : V) (ph pg : ℝ)
    (profile : fderiv ℝ p x = ph • fderiv ℝ (strength B) x + pg • fderiv ℝ (alongB B) x) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    act B (act X p) x = -act U p x ∧
    denominator ph pg (alongB B x) (strength B x) * act X p x =
      ph * s x + pg * (act B s x + act U (strength B) x + 2 * act U p x) := by
  dsimp only
  let X := K a o
  let U := corrected X B p
  let s := scalarVariation X B p
  change act B (act X p) x = -act U p x ∧
    denominator ph pg (alongB B x) (strength B x) * act X p x =
      ph * s x + pg * (act B s x + act U (strength B) x + 2 * act U p x)
  have hX := (rot_deriv a o x).differentiableAt
  have hBy : act B (act X p) x = -act U p x := corrected_pressure ho he hx hX
  refine ⟨hBy, ?_⟩
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).of_le two_le_infty
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).of_le two_le_infty
  have hh := strength_smooth hb
  have ht := act_diff hX hh
  have hy := act_diff hX hp
  have hBs : act B s x = act B (act X (strength B)) x + 2 * act B (act X p) x := by
    change fderiv ℝ (fun z => act X (strength B) z + 2 * act X p z) x (B x) = _
    rw [fderiv_add ht (hy.const_mul 2), fderiv_const_mul hy]
    rfl
  have hg : act X (alongB B) x =
      act (variation X B) (strength B) x + act B (act X (strength B)) x :=
    commutator hX (hb.differentiableAt one_le_two) hh
  have hU : act U (strength B) x =
      act (variation X B) (strength B) x + (act X p x / strength B x) * alongB B x :=
    corrected_act X B p (strength B) x
  have hKg : act X (alongB B) x = act U (strength B) x -
      (act X p x / strength B x) * alongB B x + act B s x + 2 * act U p x := by
    linarith
  have hpr : act X p x = ph * act X (strength B) x + pg * act X (alongB B) x := by
    change fderiv ℝ p x (X x) = _
    rw [profile]
    rfl
  rw [hKg] at hpr
  have hs : s x = act X (strength B) x + 2 * act X p x := rfl
  rw [hs, denominator]
  linear_combination hpr

private theorem variation_curl {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (a o : V) :
    variation (K a o) B =ᶠ[𝓝 x] QSR.Current.current (fun z => B z ×₃ K a o z) := by
  filter_upwards [ho.isOpen.mem_nhds hx] with z hz
  have hb := (smoothAt_of_near he.smoothB (subset_closure hz)).differentiableAt (by simp)
  have divK : (fieldJet (K a o) z).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, fieldJet, (rot_deriv a o z).fderiv, Fin.sum_univ_three,
      show ∀ v, crossCLM a v = a ×₃ v from fun _ => rfl, cross_apply, basisVec, Pi.single_apply]
  rw [QSR.Current.current, fieldJet_cross hb (rot_deriv a o z).differentiableAt, curl_cross_identity,
      divK, he.divZero z hz]
  simp [variation, bracket, eval_fieldJet]

/-- The trace of the actual jet of U. The bracket is locally curl(B × K),
so div W = 0 follows from equality of mixed partials. -/
theorem corrected_divergence {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (a o : V) :
    (fieldJet (corrected (K a o) B p) x).trace =
      -(act (corrected (K a o) B p) p x) / strength B x -
      act (K a o) p x * alongB B x / strength B x ^ 2 := by
  let X := K a o
  let W := variation X B
  let y := act X p
  let h := strength B
  let c := fun z => y z / h z
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).of_le two_le_infty
  have hbd := hb.differentiableAt one_le_two
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).of_le two_le_infty
  have hn : h x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  have hh : DifferentiableAt ℝ h x := (strength_smooth hb).differentiableAt one_le_two
  have hy : DifferentiableAt ℝ y x := act_diff (rot_deriv a o x).differentiableAt hp
  have hc : DifferentiableAt ℝ c x := by
    simpa only [c, div_eq_mul_inv] using hy.mul (hh.inv hn)
  have hrot : ContDiff ℝ 2 X := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have hcross : ContDiffAt ℝ 2 (fun z => B z ×₃ X z) x :=
    (crossCLM.contDiff.contDiffAt.comp x hb).clm_apply hrot.contDiffAt
  have hW := variation_curl ho he hx a o
  have hdW : DifferentiableAt ℝ W x :=
    (QSR.Current.current_differentiableAt hcross).congr_of_eventuallyEq hW
  have htW : (fieldJet W x).trace = 0 := by
    change Matrix.trace ((fun i => fderiv ℝ (variation (K a o) B) x (basisVec i)) : Jet) = 0
    rw [hW.fderiv_eq]
    exact QSR.Current.div_current_zero hcross
  have hprod : (fun z => c z * h z) =ᶠ[𝓝 x] y := by
    filter_upwards [hh.continuousAt.eventually_ne hn] with z hz using div_mul_cancel₀ (y z) hz
  have hdc := DFunLike.congr_fun (hprod.fderiv_eq (𝕜 := ℝ)) (B x)
  rw [fderiv_mul hc hh] at hdc
  change c x * alongB B x + h x * act B c x = act B y x at hdc
  have hBy := corrected_pressure (X := X) ho he hx (rot_deriv a o x).differentiableAt
  change act B y x = _ at hBy
  rw [hBy] at hdc
  have hjet : fieldJet (corrected X B p) x = fieldJet W x + fieldJet (fun z => c z • B z) x := by
    unfold fieldJet
    change (fun i => fderiv ℝ (fun z => W z + c z • B z) x (basisVec i)) = _
    rw [fderiv_add hdW (hc.smul hbd)]
    rfl
  have ht : (fieldJet (fun z => c z • B z) x).trace =
      act B c x + c x * (fieldJet B x).trace := by
    rw [act, ← eval_grad]
    simp [Matrix.trace, Matrix.diag, fieldJet, grad, fderiv_smul hc hbd, dotProduct,
      Fin.sum_univ_three]
    ring
  rw [hjet, Matrix.trace_add, htW, ht, he.divZero x hx, mul_zero, add_zero, zero_add]
  change act B c x = -(act (corrected X B p) p x) / h x - y x * alongB B x / h x ^ 2
  change y x / h x * alongB B x + h x * act B c x = _ at hdc
  field_simp [hn] at hdc ⊢
  linear_combination h x * hdc

def totalPressure (p : Scalar) (B : Field) (x : V) : ℝ := 2 * p x + strength B x

def principalTerm (b R v : V) (α η g h : ℝ) : V :=
  (-(α * g / h ^ 2)) • v - v ×₃ (η • b + (α / h ^ 2) • (b ×₃ R))

/-- Actual force balance supplies the contraction with the total pressure gradient.
The principal contraction holds for every test vector, including grad(B(s)). -/
theorem principal_contraction {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x ∈ Ω) (v : V) (α η : ℝ) :
    let R := grad (totalPressure p B) x
    B x ⬝ᵥ R = alongB B x ∧
    B x ⬝ᵥ principalTerm (B x) R v α η (alongB B x) (strength B x) =
      -(α / strength B x) * (R ⬝ᵥ v) := by
  dsimp only
  let b := B x
  let R := grad (totalPressure p B) x
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).differentiableAt (by simp)
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).of_le two_le_infty
  have hh := (strength_smooth hb).differentiableAt one_le_two
  have hR : b ⬝ᵥ R = alongB B x := by
    rw [show b ⬝ᵥ R = fderiv ℝ (totalPressure p B) x b from eval_grad _ _ _]
    change fderiv ℝ (fun y => 2 * p y + strength B y) x b = _
    rw [fderiv_add (hp.const_mul 2) hh, fderiv_const_mul hp]
    change 2 * act B p x + alongB B x = alongB B x
    rw [pressure_along he hx]
    ring
  refine ⟨hR, ?_⟩
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))
  have hh' : b ⬝ᵥ b = strength B x := rfl
  have htrip : b ⬝ᵥ (v ×₃ (b ×₃ R)) = (b ⬝ᵥ b) * (R ⬝ᵥ v) - (b ⬝ᵥ R) * (b ⬝ᵥ v) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  change b ⬝ᵥ principalTerm b R v α η (alongB B x) (strength B x) = _
  simp only [principalTerm, map_add, map_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dot_cross_self, smul_eq_mul, mul_zero, zero_add, htrip, hh', hR]
  field_simp [hn]
  ring

end QSR.RotationVariation

#print axioms QSR.RotationVariation.scalar_eq_dot
#print axioms QSR.RotationVariation.profile_differential
#print axioms QSR.RotationVariation.pressure_elimination
#print axioms QSR.RotationVariation.corrected_divergence
#print axioms QSR.RotationVariation.principal_contraction
