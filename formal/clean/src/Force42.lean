import Prefix42

/-! Forced part of the X equation on the actual mark, before evaluating
the weight-three rotational source at slot zero. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2800000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem x_pure (rows : FieldRows h r) :
    (primitiveX h r / (fr h r).a + ((p h r).u 1 ()/k h + k h*j h*(p h r).v 0 ())) /
      (3*k h) = (p h r).h () := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hk := (coeff h r).hk
  have ha : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have eq : 3*(fr h r).a*k h*(p h r).h () = δ (Cubic.M (fr h r) (p h r)) +
      Cubic.E δ (fr h r) (g h r) (p h r) := (cubic_rows h rows).1
  rw [primitiveX, ← eq]
  field_simp [hk,ha]
  ring

theorem x_reduced (rows : FieldRows h r) :
    let κ := k h
    let J := j h
    let a := (fr h r).a
    let b := (fr h r).b
    let t := (fr h r).τ ()
    let U := fun i => (p h r).u i ()
    let V := fun i => (p h r).v i ()
    let H := (p h r).h ()
    let T := fun i => (p h r).t i ()
    let Bx := (fr h r).BX ()
    let By := (fr h r).BY ()
    δ (primitiveX h r)/a + (g h r).rot 0 () =
      U 1*δ κ/κ^2 - (δ κ*J+κ*δ J)*V 0 -
        3*(κ*(t*U 0+b*V 0)-(By.1*T 0+By.2.1*U 0+By.2.2*H)) -
        (Bx.1*T 1+Bx.2.1*U 1+Bx.2.2*V 0) +
        (κ*T 1-t*V 0+2*b*U 2-3*a*U 0)/κ +
        κ*J*(t*U 1+2*b*V 1-3*a*H) + 3*δ κ*H := by
  have ha : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have da : δ (fr h r).a = 0 := δ.map_algebraMap (m.a:ℂ)
  have eq := primitive_identity δ (k h) (j h) (fr h r).a
    (Cubic.M (fr h r) (p h r)) (Cubic.E δ (fr h r) (g h r) (p h r))
    ((p h r).u 1 ()) ((p h r).v 0 ()) (Cubic.X0 δ (fr h r) (g h r) (p h r))
    (coeff h r).hk ha da (cubic_rows h rows).2.1
  dsimp only
  rw [primitiveX,eq,mul_div_cancel_left₀ _ ha,Cubic.X0,Cubic.tailPair,
    show (fr h r).k () = k h from rfl, show (fr h r).S () = j h from rfl,
    show (0 : Fin 3).succ = 1 from rfl]
  ring

theorem forced_x (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r 3
    let Z := Ylead h r 3
    let c := tilt h
    f.W 2 (δ (primitiveX h r)/(fr h r).a + (g h r).rot 0 () -
      (f.x/(2*k h^2)*primitiveX h r + (fr h r).a^2/(8*k h^8)*
        ((1-c^2)*(f.x*Z-f.y*X)+2*c*(f.x*X+f.y*Z)))) := by
  dsimp only
  rw [← x_on_mark h r f mf, x_reduced h r rows]
  have cf := coeff h r
  have bounds4 := fourth_bounds h r f rows mf
  have U := normal_cubic h r f rows mf (tangent_seq h r f rows mf)
  have V' := tail_cubic h r f rows mf U
  have t (i) : f.Sym 2 ((p h r).t i ()) 0 := Fiber.Sym.small (bounds4.tangent i)
  have wu (i) : f.Sym 2 ((p h r).u i ()) (CU h r i 0) := U i 0
  have wv (i) : f.Sym 2 ((p h r).v i ()) (CV h r i 0) := V' i 0
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have kj := mul_mem cf.km cf.jm
  have dkj := add_mem (mul_mem cf.dk cf.jm) (mul_mem cf.km cf.dj)
  have H := (((Fiber.Sym.refl bounds4.primitive).div cf.a).add
    (((wu 1).div cf.km).add (Fiber.Sym.left kj (wv 0)))).div (mul_mem three cf.km)
  rw [x_pure h r rows] at H
  have x := ((Fiber.Sym.left cf.bx.1 (t 1)).add (Fiber.Sym.left cf.bx.2.1 (wu 1))).add
    (Fiber.Sym.left cf.bx.2.2 (wv 0))
  have y := ((Fiber.Sym.left cf.bym.1 (t 0)).add (Fiber.Sym.left cf.bym.2.1 (wu 0))).add
    (Fiber.Sym.left cf.bym.2.2 H)
  have s0 := (((wu 1).right cf.dk).div (pow_mem cf.km 2)).sub (Fiber.Sym.left dkj (wv 0))
  have s1 := Fiber.Sym.left three ((Fiber.Sym.left cf.km
    ((Fiber.Sym.left cf.tau (wu 0)).add (Fiber.Sym.left cf.b (wv 0)))).sub y)
  have s2 := ((((Fiber.Sym.left cf.km (t 1)).sub (Fiber.Sym.left cf.tau (wv 0))).add
    (Fiber.Sym.left (mul_mem two cf.b) (wu 2))).sub
    (Fiber.Sym.left (mul_mem three cf.a) (wu 0))).div cf.km
  have s3 := Fiber.Sym.left kj (((Fiber.Sym.left cf.tau (wu 1)).add
    (Fiber.Sym.left (mul_mem two cf.b) (wv 1))).sub (Fiber.Sym.left (mul_mem three cf.a) H))
  have out := ((((s0.sub s1).sub x).add s2).add s3).add (Fiber.Sym.left (mul_mem three cf.dk) H)
  simpa only [onMark,xForm,mul_zero,zero_add] using out.error

end QSR.Integration.Ord.AxisField.Third
