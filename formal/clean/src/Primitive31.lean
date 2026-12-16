import Assembly30

/-! Isolate the only two weight-four derivatives in the X remainder.
The third-order primitive uses the actual mixed curl solve. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Projection QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2200000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def primitiveX := δ (Cubic.M (fr h r) (p h r)) + Cubic.E δ (fr h r) (g h r) (p h r) -
  (fr h r).a * ((p h r).u 1 ()/k h + k h*j h*(p h r).v 0 ())

theorem pure_bound (cf : Coeff h r) (rows : CubicRows h r)
    (M : f.W 2 (Cubic.M (fr h r) (p h r)))
    (E : f.W 3 (Cubic.E δ (fr h r) (g h r) (p h r)))
    (ds : f.W 1 (δ f.s)) (dl : f.W 3 (δ f.ell)) : f.W 3 ((p h r).h ()) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have w : f.W 3 (3*(fr h r).a*k h*(p h r).h ()) :=
    rows.1.symm ▸ ((M.rate ds dl).add E)
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have nz : 3*(fr h r).a*k h ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) a) cf.hk
  have b := w.div (mul_mem (mul_mem three cf.a) cf.km)
  rwa [mul_div_cancel_left₀ _ nz] at b

theorem lower_x (cf : Coeff h r) (lo : LowerBound h r f)
    (t : ∀ i, f.W 2 ((p h r).t i ())) (U : ∀ i, f.W 3 ((p h r).u i ()))
    (V : ∀ i, f.W 3 ((p h r).v i ())) (H : f.W 3 ((p h r).h ())) :
    f.W 3 (Cubic.X0 δ (fr h r) (g h r) (p h r) +
      δ ((p h r).u 1 ())/k h + k h*j h*δ ((p h r).v 0 ())) := by
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have T (i) := (t i).up (show 2 ≤ 3 by decide)
  have x := ((Fiber.W.left cf.bx.1 (T 1)).add (Fiber.W.left cf.bx.2.1 (U 1))).add
    (Fiber.W.left cf.bx.2.2 (V 0))
  have y := ((Fiber.W.left cf.bym.1 (T 0)).add (Fiber.W.left cf.bym.2.1 (U 0))).add
    (Fiber.W.left cf.bym.2.2 H)
  have first := ((lo.rot 0).add (Fiber.W.left three ((Fiber.W.left cf.km
    ((Fiber.W.left cf.tau (U 0)).add (Fiber.W.left cf.b (V 0)))).sub y))).add x
  have b := ((((Fiber.W.left cf.km (T 1)).sub (Fiber.W.left cf.tau (V 0))).add
    (Fiber.W.left (mul_mem two cf.b) (U 2))).sub (Fiber.W.left (mul_mem three cf.a) (U 0))).div cf.km
  have c := Fiber.W.left (mul_mem cf.km cf.jm) (((Fiber.W.left cf.tau (U 1)).add
    (Fiber.W.left (mul_mem two cf.b) (V 1))).sub (Fiber.W.left (mul_mem three cf.a) H))
  have z := ((first.sub b).sub c).sub (Fiber.W.left (mul_mem three cf.dk) H)
  convert z using 1
  unfold Cubic.X0 Cubic.tailPair
  rw [show (fr h r).k () = k h from rfl,show (fr h r).S () = j h from rfl]
  ring!

end QSR.Integration.Ord.AxisField.Third
