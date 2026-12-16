import Longitude36
import Cancel36
import Calculate36

/-! Transfer the measured quadratic derivatives to the longitude symbols
and then use the exact shifts from the triangular equations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2550000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem longitude_scale (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let κ := k h
    let J := j h
    let a := (fr h r).a
    let b := (fr h r).b
    let ax := 2*((fr h r).BX ()).2.1
    let bx := 2*((fr h r).BX ()).2.2-b*κ
    let ay := 2*((fr h r).BY ()).2.1+a/κ
    let byv := 2*((fr h r).BY ()).2.2+a*(κ*J)
    let l0 := QU0 h r 1*ax+QH h r f 1*bx
    let l1 := (QU1 h r 1*ax+QV0 h r 1*bx)+(QU0 h r 1*ay+QH h r f 1*byv)
    let l2 := (QU2 h r 1*ax+QV1 h r 1*bx)+(QU1 h r 1*ay+QV0 h r 1*byv)
    let l3 := QU2 h r 1*ay+QV1 h r 1*byv
    f.Sym 1 ((g h r).lng 0 ()) l0 ∧ f.Sym 1 ((g h r).lng 1 ()) l1 ∧
    f.Sym 1 ((g h r).lng 2 ()) l2 ∧ f.Sym 1 ((g h r).lng 3 ()) l3 := by
  intro κ J a b ax bx ay byv l0 l1 l2 l3
  have cf := coeff h r
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have mx : ax ∈ L h 1 := mul_mem two cf.bx.2.1
  have nx : bx ∈ L h 1 := sub_mem (mul_mem two cf.bx.2.2) (mul_mem cf.b cf.km)
  have my : ay ∈ L h 1 := add_mem (mul_mem two cf.bym.2.1) (div_mem cf.a cf.km)
  have ny : byv ∈ L h 1 :=
    add_mem (mul_mem two cf.bym.2.2) (mul_mem cf.a (mul_mem cf.km cf.jm))
  have change_source {x y t : K} (e : f.W 1 (y-x)) (w : f.Sym 1 x t) : f.Sym 1 y t := by
    refine ⟨?_,?_⟩
    · simpa only [sub_add_cancel] using (e.up (show 1 ≤ 2 by decide)).add w.bound
    · simpa only [sub_add_sub_cancel] using e.add w.error
  obtain ⟨e0,e1,e2,e3⟩ := longitude_three h r f rows mf
  have z := quad_seq h r f rows mf
  have x0 := ((z.u0 1).right mx).add ((z.pure 1).right nx)
  have x1 := ((z.u1 1).right mx).add ((z.v0 1).right nx)
  have x2 := ((z.u2 1).right mx).add ((z.v1 1).right nx)
  have y0 := ((z.u0 1).right my).add ((z.pure 1).right ny)
  have y1 := ((z.u1 1).right my).add ((z.v0 1).right ny)
  have y2 := ((z.u2 1).right my).add ((z.v1 1).right ny)
  exact ⟨change_source e0 x0,change_source e1 (x1.add y0),change_source e2 (x2.add y1),
    change_source e3 y2⟩

theorem shift_scale (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let κ := k h
    let J := j h
    let a := (fr h r).a
    let b := (fr h r).b
    let ax := 2*((fr h r).BX ()).2.1
    let bx := 2*((fr h r).BX ()).2.2-b*κ
    let ay := 2*((fr h r).BY ()).2.1+a/κ
    let byv := 2*((fr h r).BY ()).2.2+a*(κ*J)
    let t := fun i => CT h r i 0
    let l0 := QU0 h r 1*ax+QH h r f 1*bx
    let l1 := (QU1 h r 1*ax+QV0 h r 1*bx)+(QU0 h r 1*ay+QH h r f 1*byv)
    let l2 := (QU2 h r 1*ax+QV1 h r 1*bx)+(QU1 h r 1*ay+QV0 h r 1*byv)
    let l3 := QU2 h r 1*ay+QV1 h r 1*byv
    let z0 := sh0 a b (t 0) (t 1) (t 2) (t 3) l0
    let z1 := sh1 a b (t 0) (t 1) (t 2) (t 3) l1
    let z2 := sh2 a b (t 0) (t 1) (t 2) (t 3) l2
    let z3 := sh3 a b (t 0) (t 1) (t 2) (t 3) l3
    f.Sym 1 (shifts h r 0) z0 ∧ f.Sym 1 (shifts h r 1) z1 ∧
    f.Sym 1 (shifts h r 2) z2 ∧ f.Sym 1 (shifts h r 3) z3 := by
  intro κ J a b ax bx ay byv t l0 l1 l2 l3 z0 z1 z2 z3
  have cf := coeff h r
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have s (i : Fin 4) : f.Sym 1 ((p h r).t i ()) (t i) := tangent_seq h r f rows mf i 0
  obtain ⟨h0,h1,h2,h3⟩ := longitude_scale h r f rows mf
  obtain ⟨e0,e1,e2,e3⟩ := exact_shifts h r
  rw [e0,e1,e2,e3]
  exact ⟨(h0.add (Fiber.Sym.left cf.b (s 1))).div two,
    (h1.add ((Fiber.Sym.left (mul_mem two cf.b) (s 2)).sub
      (Fiber.Sym.left (mul_mem three cf.a) (s 0)))).div two,
    (h2.add ((Fiber.Sym.left (mul_mem three cf.b) (s 3)).sub
      (Fiber.Sym.left (mul_mem two cf.a) (s 1)))).div two,
    (h3.sub (Fiber.Sym.left cf.a (s 2))).div two⟩

end QSR.Integration.Ord.AxisField.Third
