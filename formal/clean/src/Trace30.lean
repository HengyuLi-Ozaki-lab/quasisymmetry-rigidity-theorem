import Numerator30
import Compress30
import Rates30

/-! The two linear combinations use only the true quadratic equations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1900000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem contracted (cf : Coeff h r) (a : Quad h r f) (rows : FieldRows h r) :
    f.W 1 (GM h r) ∧ f.W 1 (GY h r) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let x := domainParams h r
  let w := q h r
  have ck : x.K₀ ∈ L h 1 := (L h 1).algebraMap_mem (r.K₀:ℂ)
  obtain ⟨h0,h1,h2,h3⟩ := Tangent.nweights x w f cf.a cf.b ck cf.tau
    cf.bx.2.1 cf.bx.2.2 cf.bym.2.1 cf.bym.2.2 a.t a.u a.v a.pure
  obtain ⟨e0,e1,e2,e3⟩ := rates h r f cf a rows
  have hz : x.D (fun _ => 0) () = 0 := δ.map_zero
  let t := Tangent.t x w ()
  change f.W 1 (-3*k h^2*t 0+2*k h^2*j h*t 1-(1/k h^2+k h^2*j h^2)*t 2) ∧
    f.W 1 (-k h^2*t 1+2*k h^2*j h*t 2-3*(1/k h^2+k h^2*j h^2)*t 3)
  unfold t
  rw [Tangent.tangent0 x w () cf.hk hz,Tangent.tangent1 x w () cf.hk hz,
    Tangent.tangent2 x w () cf.hk hz,Tangent.tangent3 x w () cf.hk hz]
  exact compress f cf.hk (δ (w.u 0 ())) (δ (w.u 1 ())) (δ (w.u 2 ())) (δ (w.h ()))
    (δ (w.v 0 ())) (δ (w.v 1 ())) _ _ _ _ e0 e1 e2 e3 h0 h1 h2 h3

end QSR.Integration.Ord.AxisField.Third
