import QSR.Release2.circle_front_linear.interior_theorem
import QSR.AxisIntrinsic
import QSR.TransverseFlux
import QSR.TokamakMeridionalObstruction
import QSR.Release2.mb.regular_surface

/-! Nondegenerate marks obtained directly from the physical field equations. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.FluxTransport QSR.RotationVariation QSR.TransverseFlux
open QSR.TokamakMeridionalObstruction QSR.InteriorMagneticTime Matrix Set Filter
open scoped Topology ContDiff
open private generator_total from QSR.TransverseFlux
open private pressure_along from QSR.RotationVariation
open private total_action from QSR.TokamakRegularInterface

/-- On a pure-pairing level the actual transverse characteristic is a multiple
of the generator, with scalar controlled by the normal pressure derivative. -/
theorem pure_characteristic {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {x : V} (inside : x∈Ω) (pure : B x ⬝ᵥ u x=0) :
    (u x ⬝ᵥ u x) • transverse B p x=
      -(fderiv ℝ (totalPressure p B) x (grad ψ x)) • u x := by
  let R := grad (totalPressure p B) x
  have first : u x ⬝ᵥ B x=0 := by rw [dotProduct_comm,pure]
  have second : u x ⬝ᵥ R=0 := by rw [eval_grad]; exact generator_total dom eq qs inside
  have alg := (common_normal (b:=u x) first second).symm
  have cyc : u x ⬝ᵥ (B x ×₃ R)=-(fderiv ℝ (totalPressure p B) x (grad ψ x)) := by
    rw [triple_product_permutation,triple_product_permutation,←qs.crossEq x inside,←eval_grad,
      ← cross_anticomm (B x) (u x),dotProduct_neg,dotProduct_comm]
  exact alg.trans (congrArg (fun c : ℝ => c • u x) cyc)

theorem total_along_field {Ω : Set V} {B : Field} {p : Scalar} (eq : Equilibrium Ω B p)
    {x : V} (inside : x∈Ω) : fderiv ℝ (totalPressure p B) x (B x)=alongB B x := by
  change act B (totalPressure p B) x=alongB B x
  rw [total_action eq inside,pressure_along eq inside]
  simp only [mul_zero,zero_add]
  rfl

/-- The two first integrals actually used as chart labels have independent
differentials wherever the magnetic derivative of the strength is nonzero. -/
theorem label_independence {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (inside : x∈Ω)
    (regular : grad ψ x≠0) (changes : alongB B x≠0) :
    LinearIndependent ℝ ![fderiv ℝ ψ x,fderiv ℝ (totalPressure p B) x] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b ab
  have h := DFunLike.congr_fun ab (B x)
  have annih : fderiv ℝ ψ x (B x)=0 := (eval_grad ..).symm.trans (qs.flux.fieldTangent x inside)
  change a*fderiv ℝ ψ x (B x)+b*fderiv ℝ (totalPressure p B) x (B x)=0 at h
  rw [annih,mul_zero,zero_add,total_along_field eq inside] at h
  have bz := (mul_eq_zero.mp h).resolve_right changes
  have dn : fderiv ℝ ψ x≠0 := fun h => regular (by funext i; simp [grad,h])
  rw [bz,zero_smul,add_zero] at ab
  exact ⟨(smul_eq_zero.mp ab).resolve_right dn,bz⟩

/-- No local geometric chart or rotational ansatz occurs in the selection of
this single point from a nonconstant regular physical surface. -/
theorem regular_pure_mark {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (variableStrength : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ alongB B y≠0 ∧ fderiv ℝ (totalPressure p B) y (grad ψ y)≠0 ∧
      LinearIndependent ℝ ![fderiv ℝ ψ y,fderiv ℝ (totalPressure p B) y] := by
  obtain ⟨y,iy,level,bend,change⟩ := regular_level_bend_and_change dom eq qs inside regular variableStrength
  have reg := (tokamak_regular_level_geometry dom qs.flux inside regular).2.2 y ⟨subset_closure iy,level⟩
  have un : u y≠0 := fun h => reg (by rw [← qs.crossEq y iy,h,map_zero])
  have trans : transverse B p y≠0 := by
    unfold transverse
    rw [equilibrium_total_pressure_acceleration eq iy,LinearMap.map_smul]
    exact smul_ne_zero (by norm_num) bend
  refine ⟨y,iy,level,change,?_,label_independence eq qs iy reg change⟩
  intro h
  have idn := pure_characteristic dom eq qs iy (pure y (subset_closure iy) level)
  rw [h,neg_zero,zero_smul] at idn
  exact (smul_ne_zero (dotProduct_self_eq_zero.not.mpr un) trans) idn

#print axioms pure_characteristic
#print axioms total_along_field
#print axioms label_independence
#print axioms regular_pure_mark
end QSR.FrontMark
