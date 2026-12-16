import Substitute35
import Force35
import Components35
import Tangent35

/-! The forced part of the two cubic curl tests on the physical mark. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem force_formula
    (A : K → K → K → K → K → K → K → K → K → K → K → (Fin 4 → K) → (Fin 3 → K) → K) :
    onMark h r A = forced A (k h) (j h) (fr h r).a (fr h r).b (δ (k h)) (δ (j h))
      ((fr h r).τ ()) (Xlead h r 3) (Ylead h r 3) := by
  have hk := (coeff h r).hk
  obtain ⟨x,y⟩ := magnetic_columns (domainParams h r) () hk δ.map_zero
  have inv : δ (1/k h) = -δ (k h)/(k h)^2 := by
    rw [deriv_div δ _ _ hk,Derivation.map_one_eq_zero,zero_mul,one_mul,zero_sub]
  have prod : δ (k h*j h) = δ (k h)*j h + k h*δ (j h) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  unfold onMark
  rw [fr,x,y]
  change A (k h) (j h) (fr h r).a (fr h r).b (δ (k h)) (δ (j h)) ((fr h r).τ ())
    (δ (1/k h) - (fr h r).τ ()*(k h*j h))
    (δ (k h*j h)+(fr h r).τ ()/k h+(fr h r).b*k h)
    (-(fr h r).τ ()*k h-(fr h r).a/k h) (δ (k h)-(fr h r).a*(k h*j h))
    (fun i => CU h r i 0) (fun i => CV h r i 0) = _
  rw [inv,prod]
  rfl

theorem marked_forced (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r
    let Z := Ylead h r
    let Y0 := Cubic.Y0 δ (fr h r) (g h r) (p h r)
    f.W 2 (Y0 - ((g h r).rot 2 () + areaScale h r*(f.x*Z 3-f.y*X 3))) ∧
    f.W 2 (erest h r-j h*Y0 - ((g h r).rot 1 ()/2 - j h*(g h r).rot 2 () +
      6*dotScale h r*(X 1*X 2+Z 1*Z 2))) := by
  intro X Z Y0
  have cf := coeff h r
  have U := normal_cubic h r f rows mf (tangent_seq h r f rows mf)
  obtain ⟨ys,es⟩ := substitute_forms h r f rows mf U (tail_cubic h r f rows mf U)
  have ha : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  obtain ⟨yy,ee⟩ := forced_forms (k h) (j h) (fr h r).a (fr h r).b (δ (k h)) (δ (j h))
    ((fr h r).τ ()) (Xlead h r 3) (Ylead h r 3) cf.hk ha
  obtain ⟨xx,zz⟩ := measured_xy h r f mf
  rw [← force_formula,← xx,← zz] at yy
  rw [← force_formula,← force_formula,← xx,← zz] at ee
  change onMark h r yForm = areaScale h r*(f.x*Z 3-f.y*X 3) at yy
  change onMark h r eForm-j h*onMark h r yForm =
    -2*dotScale h r*(f.x*X 3+f.y*Z 3) at ee
  refine ⟨(ys.congr (congrArg ((g h r).rot 2 () + ·) yy)).error,?_⟩
  have B0 := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide) (scales h r).2.2.1
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have low := Fiber.W.left (mul_mem (neg_mem two) B0) (jet_radial h r f rows mf).2
  have target := es.sub (Fiber.Sym.left cf.jm ys)
  suffices f.Sym 2 (erest h r-j h*Y0)
      ((g h r).rot 1 ()/2 - j h*(g h r).rot 2 () + 6*dotScale h r*(X 1*X 2+Z 1*Z 2)) from
    this.error
  apply target.replace
  have eq : (g h r).rot 1 ()/2 + onMark h r eForm -
      j h*((g h r).rot 2 () + onMark h r yForm) -
      ((g h r).rot 1 ()/2 - j h*(g h r).rot 2 () + 6*dotScale h r*(X 1*X 2+Z 1*Z 2)) =
      -2*dotScale h r*(f.x*X 3+f.y*Z 3+3*(X 1*X 2+Z 1*Z 2)) := by
    linear_combination ee
  rw [eq]
  exact low

end QSR.Integration.Ord.AxisField.Third
