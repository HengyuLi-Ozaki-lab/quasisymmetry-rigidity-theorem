import Base37

/-! The undifferentiated tangential numerators differ from their linear
terms only by first-layer quantities. This step uses the algebraic
solution for the quadratic tangent slots, with no differential equation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2800000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem numer_differences (x : Params K Unit) (w : Position K Unit 2)
    (d e G : K) :
    let c : DataG := ⟨x.k (),x.S (),x.a,x.b,d,e,x.τ (),
      ((frame x).BX ()).2.1,((frame x).BX ()).2.2,
      ((frame x).BY ()).2.1,((frame x).BY ()).2.2,G⟩
    let z : Slots := ⟨w.u 0 (),w.u 1 (),w.u 2 (),w.h (),w.v 0 (),w.v 1 ()⟩
    let u := Tangent.U x ()
    let v := Tangent.Vx x ()
    let y := Tangent.W x ()
    let l := Tangent.Z x ()
    let κ := x.k ()
    let j := x.S ()
    Tangent.n0 x w () - c.n0 z = (κ*w.t 0 ()+u)/κ + κ*j*v ∧
    Tangent.n1 x w () - c.n1 z = (κ*w.t 1 ()+y)/κ + κ*j*l + κ*v - x.K₀/2 ∧
    Tangent.n2 x w () - c.n2 z = (κ*w.t 2 ())/κ + κ*l ∧
    Tangent.n3 x w () - c.n3 z = 0 := by
  dsimp only [Tangent.n0,Tangent.n1,Tangent.n2,Tangent.n3,
    Tangent.U,Tangent.Vx,Tangent.W,Tangent.Z,DataG.n0,DataG.n1,DataG.n2,DataG.n3]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem numer_terms (_rows : FieldRows h r) (_mf : MeasuredFiber h f) :
    let w := q h r
    let x := domainParams h r
    let c := coefficientsG h r
    let z := realQ h r
    f.W 0 (Tangent.n0 x w () - c.n0 z) ∧ f.W 0 (Tangent.n1 x w () - c.n1 z) ∧
    f.W 0 (Tangent.n2 x w () - c.n2 z) ∧ f.W 0 (Tangent.n3 x w () - c.n3 z) := by
  intro w x c z
  have cf := coeff h r
  have a := quadratic h r f
  have m : x.k () ∈ L h 1 := cf.km
  have kj : x.k () * x.S () ∈ L h 1 := mul_mem cf.km cf.jm
  have U : Tangent.U x () ∈ L h 1 := cf.bx.2.1
  have V : Tangent.Vx x () ∈ L h 1 := sub_mem cf.bx.2.2 (mul_mem cf.b cf.km)
  have Y : Tangent.W x () ∈ L h 1 := add_mem cf.bym.2.1 (div_mem cf.a cf.km)
  have Z : Tangent.Z x () ∈ L h 1 := add_mem cf.bym.2.2 (mul_mem cf.a kj)
  have K0 : x.K₀ ∈ L h 1 := (L h 1).algebraMap_mem (r.K₀:ℂ)
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have T (i : Fin 3) : x.k ()*w.t i () ∈ L h 1 := mul_mem m (a.t i)
  obtain ⟨e0,e1,e2,e3⟩ := numer_differences x w (δ (k h)) (δ (j h)) (areaScale h r)
  refine ⟨Fiber.W.base ?_, Fiber.W.base ?_, Fiber.W.base ?_, Fiber.W.base ?_⟩
  · exact e0.symm ▸ add_mem (div_mem (add_mem (T 0) U) m) (mul_mem kj V)
  · exact e1.symm ▸ sub_mem (add_mem (add_mem (div_mem (add_mem (T 1) Y) m)
      (mul_mem kj Z)) (mul_mem m V)) (div_mem K0 two)
  · exact e2.symm ▸ add_mem (div_mem (T 2) m) (mul_mem m Z)
  · exact e3.symm ▸ zero_mem (L h 1)

end QSR.Integration.Ord.AxisField.Third
