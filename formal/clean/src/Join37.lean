import Numer37
import Rates37
import Transfer37
import Replace37
import ContrMark37

/-! The two tangent traces, with the R row imposed before differentiating. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2200000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem real_trace (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let c := coefficientsG h r
    let z := realQ h r
    f.W 0 (GM h r-c.mTrace z f.s) ∧ f.W 0 (GY h r-c.yTrace z f.s) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro c z
  have hk := (coeff h r).hk
  let x := domainParams h r
  let w := q h r
  let t := Tangent.t x w ()
  have hz : x.D (fun _ => 0) () = 0 := δ.map_zero
  obtain ⟨a,b,d,e⟩ := numer_terms h r f rows mf
  obtain ⟨h0,h1,h2,h3⟩ := rate_terms h r f rows mf
  change f.W 0 ((-3*k h^2*t 0 + 2*k h^2*j h*t 1 - (1/k h^2+k h^2*j h^2)*t 2)-c.mTrace z f.s) ∧
    f.W 0 ((-k h^2*t 1 + 2*k h^2*j h*t 2 - 3*(1/k h^2+k h^2*j h^2)*t 3)-c.yTrace z f.s)
  unfold t
  rw [Tangent.tangent0 x w () hk hz,Tangent.tangent1 x w () hk hz,
    Tangent.tangent2 x w () hk hz,Tangent.tangent3 x w () hk hz]
  exact compress_errors f hk (δ (w.u 0 ())) (δ (w.u 1 ())) (δ (w.u 2 ()))
    (δ (w.h ())) (δ (w.v 0 ())) (δ (w.v 1 ())) _ _ _ _ _ _ _ _ _ _ _ _
      h0 h1 h2 h3 a b d e

theorem tangent_symbols (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let a := (fr h r).a
    let l := (domainParams h r).lam
    let X := Xlead h r 1
    let Z := Ylead h r 1
    f.W 0 (GY h r - areaScale h r*(f.x*Z-f.y*X+f.x*f.s/4)) ∧
    f.W 0 (GM h r-j h*GY h r-dotScale h r*(3*f.y/2-1+k h^2*l/a)*f.s) := by
  obtain ⟨m0,y0⟩ := real_trace h r f rows mf
  obtain ⟨y1,m1⟩ := trace_replace h r f rows mf
  obtain ⟨y2,m2⟩ := principal_G h r f rows mf
  have y := y0.add y1
  have u := m0.add m1
  rw [sub_add_sub_cancel] at y u
  intro a l X Z
  constructor
  · simpa only [sub_add_sub_cancel] using y.add y2
  · convert (u.sub (Fiber.W.left (coeff h r).jm y)).add m2 using 1
    dsimp only [l,a]
    ring

end QSR.Integration.Ord.AxisField.Third
