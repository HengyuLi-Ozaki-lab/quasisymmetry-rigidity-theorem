import Base37
import Trace37

/-! Principal parts of the four derivative contractions of the
quadratic solve, including the first-layer correction to the trace. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open private lowerX curl_two rot_base from Rates30
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2200000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem first_contraction (rows : FieldRows h r) :
    let w := q h r
    2*k h*δ (w.h ()) - δ (w.u 1 ())/k h - k h*j h*δ (w.v 0 ()) -
      (coefficientsG h r).e0 (realQ h r) ∈ L h 1 := by
  intro w
  have cf := coeff h r
  have first := curl_two δ (fr h r) (completeLayers (domainParams h r)).two w
    (fun _ => rfl) (rows.1 ())
  change 2*k h*δ (w.h ()) - δ (w.u 1 ())/k h - k h*j h*δ (w.v 0 ()) = _ at first
  rw [first]
  obtain ⟨bx,byc⟩ := magnetic_columns (domainParams h r) () cf.hk δ.map_zero
  have ex : ((fr h r).BX ()).1 = 1 := by rw [fr,bx]
  have ey : ((fr h r).BY ()).1 = 0 := by rw [fr,byc]
  have eq : lowerX (fr h r) w = -(coefficientsG h r).e0 (realQ h r) := by
    unfold lowerX
    rw [ex,ey]
    simp only [DataG.e0,coefficientsG,realQ,w,
      show (fr h r).k () = k h from rfl, show (fr h r).S () = j h from rfl]
    field_simp [cf.hk]
    ring
  rw [eq]
  ring_nf
  exact neg_mem (rot_base h r)

private theorem second_contraction (mf : MeasuredFiber h f) :
    let w := q h r
    k h*δ (w.v 0 ()) - 2/k h*δ (w.u 2 ()) - 2*k h*j h*δ (w.v 1 ()) -
      (coefficientsG h r).e1 (realQ h r) f.s ∈ L h 1 := by
  intro w
  have two : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have eq : k h*δ (w.v 0 ()) - 2/k h*δ (w.u 2 ()) - 2*k h*j h*δ (w.v 1 ()) -
      (coefficientsG h r).e1 (realQ h r) f.s =
      δ (k h*w.v 0 ()-2/k h*w.u 2 ()-2*k h*j h*w.v 1 ()) - areaScale h r*f.s := by
    simp only [DataG.e1,coefficientsG,realQ,w,map_sub,Derivation.leibniz,smul_eq_mul,
      deriv_div δ 2 (k h) (coeff h r).hk,two]
    ring
  rw [eq]
  exact trace_delta h r f mf

theorem rate_terms (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let w := q h r
    let c := coefficientsG h r
    let z := realQ h r
    f.W 0 (2*k h*δ (w.h ()) - δ (w.u 1 ())/k h - k h*j h*δ (w.v 0 ()) - c.e0 z) ∧
    f.W 0 (k h*δ (w.v 0 ()) - 2/k h*δ (w.u 2 ()) - 2*k h*j h*δ (w.v 1 ()) - c.e1 z f.s) ∧
    f.W 0 (δ (w.v 0 ())+k h^2*(2*δ (w.u 0 ())-j h*δ (w.u 1 ())) - c.e2 z) ∧
    f.W 0 (δ (w.v 1 ())+k h^2*(δ (w.u 1 ())-j h*2*δ (w.u 2 ()))/2 - c.e3 z) := by
  intro w c z
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  refine ⟨.base (first_contraction h r rows),.base (second_contraction h r f mf),?_,?_⟩
  all_goals
    have two : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
    obtain ⟨v0,v1,_⟩ := binormal_offsets h r f mf
  · have eq : δ (w.v 0 ())+k h^2*(2*δ (w.u 0 ())-j h*δ (w.u 1 ())) - c.e2 z = 0 := by
      simp only [c,z,DataG.e2,coefficientsG,realQ,w,v0,pow_two,map_sub,map_neg,
        Derivation.leibniz,smul_eq_mul,two]
      ring
    rw [eq]
    exact .base (zero_mem _)
  · have eq : δ (w.v 1 ())+k h^2*(δ (w.u 1 ())-j h*2*δ (w.u 2 ()))/2 - c.e3 z = 0 := by
      simp only [c,z,DataG.e3,coefficientsG,realQ,w,v1,deriv_div δ _ 2 two_ne_zero,
        pow_two,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,two]
      ring
    rw [eq]
    exact .base (zero_mem _)

end QSR.Integration.Ord.AxisField.Third
