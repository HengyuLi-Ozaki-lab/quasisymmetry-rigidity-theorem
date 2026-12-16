import QSR.TokamakRegularInterface
import QSR.TokamakFourthOrderInequality
import QSR.Release2.a3_product.physical_tag

/-! Elimination using differential labels (T,eT) on a real regular field patch.
The same coefficient functions work simultaneously for all rigid rotations. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.FluxTransport QSR.RotationVariation QSR.VacuumRank QSR.RotationCurl
open QSR.ProductPhase QSR.Current Matrix Filter Set
open scoped ContDiff Topology
open private total_action ratio_action lambda_smooth deriv_smooth from QSR.TokamakRegularInterface
open private rot_deriv from QSR.RotationVariation

def eField (B : Field) (x : V) := (Real.sqrt (strength B x))⁻¹ • B x
theorem eField_eq_unit (B : Field) : eField B=unitField B := by
  funext x i; simp [eField,unitField,div_eq_mul_inv,mul_comm]

def labelQ (B : Field) (p : Scalar) := act (eField B) (totalPressure p B)
def CramerAt (B : Field) (p ψ l m : Scalar) (x : V) : Prop :=
  fderiv ℝ ψ x=l x • fderiv ℝ (totalPressure p B) x+m x • fderiv ℝ (labelQ B p) x
def weight (B : Field) (m : Scalar) (x : V) : ℝ := m x/Real.sqrt (strength B x)
def fluxRow (B : Field) (p l m : Scalar) (x : V) : V→L[ℝ]ℝ :=
  (2*(l x-m x*act B (totalPressure p B) x/(2*strength B x*Real.sqrt (strength B x)))) • dotCLM (B x)
  + weight B m x • fderiv ℝ (totalPressure p B) x

private theorem positive_strength {Ω : Set V} {B : Field} {p : Scalar} (he : Equilibrium Ω B p)
    {x : V} (hx : x∈Ω) : 0<strength B x :=
  lt_of_le_of_ne (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_self_nonneg (B x i)))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr (he.nonzero x (subset_closure hx))))

private theorem total_smooth {Ω : Set V} {B : Field} {p : Scalar} (he : Equilibrium Ω B p)
    {x : V} (hx : x∈Ω) : ContDiffAt ℝ ∞ (totalPressure p B) x :=
  (contDiffAt_const.mul (smoothAt_of_near he.smoothP (subset_closure hx))).add
    (data_smooth (smoothAt_of_near he.smoothB (subset_closure hx))).1

private theorem sqrtInverse {Ω : Set V} {B : Field} {p : Scalar}
    (he : Equilibrium Ω B p) {x : V} (hx : x∈Ω) :
    HasFDerivAt (fun z => (Real.sqrt (strength B z))⁻¹)
      ((-(1/(2*strength B x*Real.sqrt (strength B x)))) • fderiv ℝ (strength B) x) x := by
  have h := positive_strength he hx
  have r := Real.sqrt_pos.mpr h
  have sh := (data_smooth (smoothAt_of_near he.smoothB (subset_closure hx))).1
  have d := (hasDerivAt_inv r.ne').comp_hasFDerivAt x
    (((sh.differentiableAt (by simp)).hasFDerivAt).sqrt h.ne')
  convert d using 1
  rw [smul_smul]
  congr 1
  field_simp [h.ne',r.ne']
  nlinarith only [Real.sq_sqrt h.le,congrArg (fun t : ℝ => 2*t*Real.sqrt (strength B x)) (Real.sq_sqrt h.le)]

/-- Rotation of the actual normalized magnetic velocity. The pressure term
cancels against the derivative of the speed normalization. -/
theorem normalized_variation {Ω : Set V} {B : Field} {p : Scalar}
    (he : Equilibrium Ω B p) {x : V} (hx : x∈Ω) (a o : V) :
    let X := K a o
    let h := strength B x
    let U := corrected X B p
    let s := scalarVariation X B p x
    variation X (eField B) x = (Real.sqrt h)⁻¹ • U x - (s/(2*h*Real.sqrt h)) • B x := by
  dsimp only
  let X := K a o
  let h := strength B x
  have hp : 0<h := positive_strength he hx
  have rp := Real.sqrt_pos.mpr hp
  have diff := (sqrtInverse he hx).smul ((smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (eField B) x (X x)-fderiv ℝ X x ((Real.sqrt h)⁻¹ • B x)=_
  rw [show fderiv ℝ (eField B) x=_ from diff.fderiv,map_smul]
  ext i
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    corrected,variation,scalarVariation,act,Pi.sub_apply,Pi.smul_apply,Pi.add_apply]
  dsimp only [X,h]
  field_simp [hp.ne',rp.ne']
  ring

/-- The actual Cramer coframe yields the angular flux, with its entire
zeroth-order term linear in U and its one derivative equal to B(s). -/
theorem flux_from_cramer {Ω : Set V} {B : Field} {p ψ l m : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) {x : V} (hx : x∈Ω) (cr : CramerAt B p ψ l m x)
    (a o : V) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    act X ψ x=weight B m x*act B s x+fluxRow B p l m x (U x) := by
  intro X U s
  let T := totalPressure p B
  let E := eField B
  let r := Real.sqrt (strength B x)
  have kt : act X T =ᶠ[𝓝 x] s := by
    filter_upwards [ho.isOpen.mem_nhds hx] with z hz
    exact (total_action he hz X).trans (add_comm ..)
  have dE := (sqrtInverse he hx).smul ((smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
  have q := commutator (f:=T) (rot_deriv a o x).differentiableAt dE.differentiableAt
    ((total_smooth he hx).of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top))
  have norm := normalized_variation he hx a o
  change variation X E x=r⁻¹ • U x-(s x/(2*strength B x*r)) • B x at norm
  change act X (labelQ B p) x = fderiv ℝ T x (variation X E x)+fderiv ℝ (act X T) x (r⁻¹ • B x) at q
  rw [norm,kt.fderiv_eq (𝕜:=ℝ),map_sub,map_smul,map_smul,map_smul] at q
  change act X (labelQ B p) x=r⁻¹*act U T x-(s x/(2*strength B x*r))*act B T x+r⁻¹*act B s x at q
  have cov := DFunLike.congr_fun cr (X x)
  change act X ψ x=l x*act X T x+m x*act X (labelQ B p) x at cov
  rw [kt.self_of_nhds,q] at cov
  have pair : s x=2*(B x ⬝ᵥ U x) := scalar_eq_dot he hx a o
  rw [cov,pair]
  change _=m x/r*act B s x+
    (2*(l x-m x*act B T x/(2*strength B x*r))*(B x ⬝ᵥ U x)+m x/r*act U T x)
  ring

def pressureWeight (B : Field) (ψ m : Scalar) (P : ℝ→ℝ) (x : V) := deriv P (ψ x)*weight B m x
def pressureRow (B : Field) (p ψ l m : Scalar) (P : ℝ→ℝ) (x : V) : V→L[ℝ]ℝ :=
  deriv P (ψ x) • fluxRow B p l m x
def lambdaFactor (B : Field) (ψ : Scalar) (P C : ℝ→ℝ) (x : V) :=
  tokamakRegularLambdaFlux P C ψ B x-2*deriv P (ψ x)*tokamakRegularLambdaStrength P C ψ B x
def ratioWeight (B : Field) (ψ m : Scalar) (P C : ℝ→ℝ) (x : V) :=
  lambdaFactor B ψ P C x*weight B m x
def ratioRow (B : Field) (p ψ l m : Scalar) (P C : ℝ→ℝ) (x : V) : V→L[ℝ]ℝ :=
  (2*tokamakRegularLambdaStrength P C ψ B x) • dotCLM (B x)+lambdaFactor B ψ P C x • fluxRow B p l m x

theorem eliminated_actions {Ω : Set V} {B u : Field} {p ψ l m : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} {P C : ℝ→ℝ}
    (regular : ∀ᶠ z in 𝓝 x,TokamakRegularProfileAt Ω B u p ψ P C z)
    (cr : CramerAt B p ψ l m x) (a o : V) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    act X p x=pressureWeight B ψ m P x*act B s x+pressureRow B p ψ l m P x (U x) ∧
    act X (currentRatio B) x=ratioWeight B ψ m P C x*act B s x+ratioRow B p ψ l m P C x (U x) := by
  intro X U s
  have pt := regular.self_of_nhds
  have delta := flux_from_cramer ho he pt.mem cr a o
  change act X ψ x=weight B m x*act B s x+fluxRow B p l m x (U x) at delta
  have pr : act X p x=deriv P (ψ x)*act X ψ x := DFunLike.congr_fun pt.dp (X x)
  have h := ratio_action he qs regular X
  have pair := scalar_eq_dot he pt.mem a o
  change act X (strength B) x+2*act X p x=2*(B x ⬝ᵥ U x) at pair
  have str : act X (strength B) x=2*(B x ⬝ᵥ U x)-2*deriv P (ψ x)*act X ψ x := by rw [pr] at pair;linarith only [pair]
  constructor
  · rw [pr,delta]
    change _=deriv P (ψ x)*weight B m x*act B s x+deriv P (ψ x)*fluxRow B p l m x (U x)
    ring
  · rw [h,str,delta]
    simp only [ratioWeight,ratioRow,lambdaFactor,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change _=_+(2*tokamakRegularLambdaStrength P C ψ B x*(B x ⬝ᵥ U x)+_)
    ring

#print axioms normalized_variation
#print axioms flux_from_cramer
#print axioms eliminated_actions
end QSR.FrontCramer
