import QSR.Release2.a3_divergence.divergence_estimate_local

noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.ProductPhase Set Filter
open scoped Topology ContDiff

/-- Pull back a genuine Euclidean scalar and its coefficients onto the reference space. -/
def rescaleScalar (f : Smooth) (y : V) (ρ : ℝ) : Smooth :=
  ⟨fun z => f (y+ρ • z), f.regular.comp (contDiff_const.add (contDiff_const.smul contDiff_id))⟩
def rescaleMatrix (A : MatrixField) (y : V) (ρ : ℝ) : MatrixField :=
  fun i j => rescaleScalar (A i j) y ρ

theorem rescale_derivative (i : Fin 3) (f : Smooth) (y : V) (ρ : ℝ) :
    D i (rescaleScalar f y ρ)=cn ρ * rescaleScalar (D i f) y ρ := by
  apply (Smooth.mk.injEq ..).mpr
  funext z
  change fderiv ℝ (fun z => f (y + ρ • z)) z (basisVec i)=ρ* fderiv ℝ f.value (y+ρ • z) (basisVec i)
  have h := ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul ρ).const_add y
  change fderiv ℝ (f.value ∘ fun x => y+ρ • id x) z (basisVec i)=_
  rw [(f.regular.differentiable (by simp) _ |>.hasFDerivAt.comp z h).fderiv]
  simp

theorem rescale_symmetric {A : MatrixField} (hs : Symmetric A) (y : V) (ρ : ℝ) :
    Symmetric (rescaleMatrix A y ρ) :=
  fun i j => congrArg (fun f => rescaleScalar f y ρ) (hs i j)

def Joint (a : ℝ→Smooth) := ContDiff ℝ ∞ (fun q : ℝ×V => a q.1 q.2)
private theorem joint_fixed (w : Smooth) : Joint (fun _ => w) := w.regular.comp contDiff_snd
private theorem joint_add {a b : ℝ→Smooth} (ha : Joint a) (hb : Joint b) :
    Joint (fun r => a r+b r) := ha.add hb
private theorem joint_sub {a b : ℝ→Smooth} (ha : Joint a) (hb : Joint b) :
    Joint (fun r => a r-b r) := ha.sub hb
private theorem joint_mul {a b : ℝ→Smooth} (ha : Joint a) (hb : Joint b) :
    Joint (fun r => a r*b r) := ha.mul hb
private theorem joint_total {a : ℝ→Fin 3→Smooth} (h : ∀ i, Joint (fun r => a r i)) :
    Joint (fun r => total (a r)) := joint_add (joint_add (h 0) (h 1)) (h 2)
theorem joint_D {a : ℝ→Smooth} (h : Joint a) (i : Fin 3) : Joint (fun ρ => D i (a ρ)) := by
  let g := fun (q : ℝ×V) (x : V) => a q.1 x
  have sm : ContDiff ℝ ∞ (Function.uncurry g) :=
    h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact sm.fderiv_apply (g:=fun q : ℝ×V => q.2) (k:=fun _ => basisVec i) contDiff_snd contDiff_const (by simp)

theorem joint_rescale (f : Smooth) (y : V) : Joint (rescaleScalar f y) :=
  f.regular.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd))

section Family
variable {A : ℝ→MatrixField} {v : ℝ→VectorField} {f : ℝ→Smooth}
private theorem joint_agrad (hA : ∀ i j,Joint (fun r => A r i j)) (hf : Joint f) (i : Fin 3) :
    Joint (fun r => aGrad (A r) (f r) i) := joint_total fun j => joint_mul (hA i j) (joint_D hf j)
private theorem joint_along (hv : ∀ j,Joint (fun r => v r j)) (hf : Joint f) :
    Joint (fun r => along (v r) (f r)) := joint_total fun j => joint_mul (hv j) (joint_D hf j)
private theorem joint_DA (hA : ∀ i j,Joint (fun r => A r i j)) (hf : Joint f) :
    Joint (fun r => DA (A r) (f r)) := joint_total fun i => joint_D (joint_agrad hA hf i) i
private theorem joint_energy (hA : ∀ i j,Joint (fun r => A r i j)) (hf : Joint f) :
    Joint (fun r => energy (A r) (f r)) := joint_along (joint_agrad hA hf) hf
private theorem joint_rate (hA : ∀ i j,Joint (fun r => A r i j)) (hf : Joint f) :
    Joint (fun r => rateB (A r) (f r)) := joint_along (joint_agrad hA hf) (joint_energy hA hf)
end Family

open private bulkCoeff mag from QSR.Release2.a3_divergence.divergence_convex_jets
/-- The actual quadratic-form coefficient entries, before any gradient of a test is chosen. -/
def gradientEntry (A : MatrixField) (S : Smooth) (j k : Fin 3) := bulkCoeff A S j k
private theorem joint_entry {A : ℝ→MatrixField} (hA : ∀ i j,Joint (fun r => A r i j)) (S : Smooth) (j k : Fin 3) :
    Joint (fun r => gradientEntry (A r) S j k) :=
  joint_sub (joint_mul (joint_fixed (cn 4)) (joint_total fun i => joint_mul (hA i j)
      (joint_D (joint_agrad hA (joint_fixed S) k) i)))
    (joint_mul (joint_fixed (cn 2)) (joint_along (joint_agrad hA (joint_fixed S)) (hA j k)))

/-- Joint smoothness for all coefficients that enter the two-layer energy argument. -/
theorem rescaled_jets (A : MatrixField) (y : V) (φ : Smooth) :
    let Ar := rescaleMatrix A y
    Joint (fun r => DA (Ar r) (phaseC (Ar r) φ)) ∧ Joint (fun _ => gradSq φ) ∧
    Joint (fun r => phaseB (Ar r) φ) ∧ Joint (fun r => rateB (Ar r) φ) ∧
    (∀ j k,Joint (fun r => gradientEntry (Ar r) φ j k)) ∧
    (∀ j,Joint (fun r => columnDrift (Ar r) j)) := by
  let hA := fun i j => joint_rescale (A i j) y
  exact ⟨joint_DA hA (joint_DA hA (joint_fixed φ)),joint_fixed _,joint_energy hA (joint_fixed φ),
    joint_rate hA (joint_fixed φ),joint_entry hA φ,fun j => joint_total fun i => joint_D (hA i j) i⟩

theorem rescaled_bulk_continuous (A : MatrixField) (y : V) (S : Smooth) :
    Continuous (fun q : ℝ×V => bulkSize (rescaleMatrix A y q.1) S q.2) :=
  continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ =>
    (joint_entry (A:=rescaleMatrix A y) (fun k l => joint_rescale (A k l) y) S i j).continuous.abs

#print axioms rescale_derivative
#print axioms rescale_symmetric
#print axioms joint_D
#print axioms rescaled_jets
#print axioms rescaled_bulk_continuous
end QSR.Divergence
