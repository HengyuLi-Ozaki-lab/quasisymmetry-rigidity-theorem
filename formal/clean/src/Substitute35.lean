import EndForms35

/-! Evaluate the two linear forms of the cubic curl on the measured data.
The lower rotational terms remain explicit. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def onMark (A : K → K → K → K → K → K → K → K → K → K → K → (Fin 4 → K) → (Fin 3 → K) → K) :=
  A (k h) (j h) (fr h r).a (fr h r).b (δ (k h)) (δ (j h)) ((fr h r).τ ())
    ((fr h r).BX ()).2.1 ((fr h r).BX ()).2.2 ((fr h r).BY ()).2.1 ((fr h r).BY ()).2.2
    (fun i => CU h r i 0) (fun i => CV h r i 0)

theorem substitute_forms (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (U : NormalSeq h r f) (V' : TailSeq h r f) :
    f.Sym 2 (Cubic.Y0 δ (fr h r) (g h r) (p h r)) ((g h r).rot 2 () + onMark h r yForm) ∧
    f.Sym 2 (erest h r) ((g h r).rot 1 ()/2 + onMark h r eForm) := by
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have cf := coeff h r
  have lo := lower_bound h r f cf (quadratic h r f) ds
  have rot (i) : f.Sym 2 ((g h r).rot i ()) ((g h r).rot i ()) := Fiber.Sym.refl (lo.rot i)
  have t (i) : f.Sym 2 ((p h r).t i ()) 0 :=
    Fiber.Sym.small ((fourth_bounds h r f rows mf).tangent i)
  have wu (i) : f.Sym 2 ((p h r).u i ()) (CU h r i 0) := U i 0
  have wv (i) : f.Sym 2 ((p h r).v i ()) (CV h r i 0) := V' i 0
  have tail {x : K × K × K} (hx : x.1 ∈ L h 1 ∧ x.2.1 ∈ L h 1 ∧ x.2.2 ∈ L h 1)
      (i : Fin 3) : f.Sym 2 (Cubic.tailPair (p h r) i x)
        (x.2.1 * CU h r i.succ 0 + x.2.2 * CV h r i 0) := by
    apply (((Fiber.Sym.left hx.1 (t i.succ)).add
      (Fiber.Sym.left hx.2.1 (wu i.succ))).add (Fiber.Sym.left hx.2.2 (wv i))).congr
    rw [mul_zero,zero_add]
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have kj := mul_mem cf.km cf.jm
  have dkj := add_mem (mul_mem cf.dk cf.jm) (mul_mem cf.km cf.dj)
  have middle := ((Fiber.Sym.left cf.tau (wu 2)).add
    (Fiber.Sym.left (mul_mem three cf.b) (wv 2))).sub
      (Fiber.Sym.left (mul_mem two cf.a) (wv 0))
  constructor
  · have s0 := ((rot 2).add (Fiber.Sym.left cf.km middle)).sub (tail cf.bym 1)
    have s1 := (((Fiber.Sym.left cf.km (t 3)).sub
      (Fiber.Sym.left cf.tau (wv 2))).sub (Fiber.Sym.left cf.a (wu 2))).div cf.km
    have s2 := Fiber.Sym.left kj
      ((Fiber.Sym.left cf.tau (wu 3)).sub (Fiber.Sym.left cf.a (wv 1)))
    have s3 := Fiber.Sym.left three (((tail cf.bx 2).sub s1).sub s2)
    apply ((((s0.add s3).sub (Fiber.Sym.left cf.dk (wv 1))).sub
      (((Fiber.Sym.left three (wu 3)).right cf.dk).div (pow_mem cf.km 2))).add
      (Fiber.Sym.left (mul_mem three dkj) (wv 2))).congr
    simp only [onMark,yForm,mul_zero,show (1:Fin 3).succ = 2 from rfl,
      show (2:Fin 3).succ = 3 from rfl]
    ring
  · have s0 := (((rot 1).div two).add (Fiber.Sym.left cf.km
      ((Fiber.Sym.left cf.tau (wu 1)).add (Fiber.Sym.left (mul_mem two cf.b) (wv 1))))).sub
        (tail cf.bym 0)
    have s1 := ((((Fiber.Sym.left cf.km (t 2)).sub
      (Fiber.Sym.left cf.tau (wv 1))).add (Fiber.Sym.left (mul_mem three cf.b) (wu 3))).sub
      (Fiber.Sym.left (mul_mem two cf.a) (wu 1))).div cf.km
    have s2 := Fiber.Sym.left kj middle
    have s3 := (((((s0.add (tail cf.bx 1)).sub s1).sub s2).sub
      (Fiber.Sym.left cf.dk (wv 0))).sub (((wu 2).right cf.dk).div (pow_mem cf.km 2))).add
      (Fiber.Sym.left dkj (wv 1))
    apply (s3.sub (Fiber.Sym.left cf.a (((wu 1).div cf.km).add
      (Fiber.Sym.left kj (wv 0))))).congr
    simp only [onMark,eForm,mul_zero,show (0:Fin 3).succ = 1 from rfl,
      show (1:Fin 3).succ = 2 from rfl]
    ring

end QSR.Integration.Ord.AxisField.Third
