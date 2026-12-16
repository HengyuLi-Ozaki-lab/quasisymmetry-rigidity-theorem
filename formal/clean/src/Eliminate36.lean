import LongScale36

/-! The longitudinal and spin terms cancel the derivatives of the
coefficients of both trace forms. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2300000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem cancel_lower (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let κ := k h
    let J := j h
    let t := fun i => (p h r).t i ()
    let z := shifts h r
    f.W 1 (CM κ J (z 0) (z 1) (z 2) - dotM κ J (δ κ) (δ J) (t 0) (t 1) (t 2)) ∧
    f.W 1 (CY κ J (z 1) (z 2) (z 3) - dotY κ J (δ κ) (δ J) (t 1) (t 2) (t 3)) := by
  intro κ J t z
  obtain ⟨a,b,c,d⟩ := shift_scale h r f rows mf
  obtain ⟨x,y⟩ := cancel_terms h r f
  have w := tangent_seq h r f rows mf
  have cf := coeff h r
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  have four : (4:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 4
  have six : (6:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 6
  have kk := pow_mem cf.km 2
  have jj := pow_mem cf.jm 2
  have kl := add_mem (div_mem (one_mem (L h 1)) kk) (mul_mem kk jj)
  have kj := mul_mem (mul_mem two kk) cf.jm
  have lin := add_mem (mul_mem (mul_mem (mul_mem four cf.km) cf.dk) cf.jm)
    (mul_mem (mul_mem two kk) cf.dj)
  have last := add_mem (add_mem (div_mem (mul_mem (neg_mem two) cf.dk) (pow_mem cf.km 3))
    (mul_mem (mul_mem (mul_mem two cf.km) cf.dk) jj))
    (mul_mem (mul_mem (mul_mem two kk) cf.jm) cf.dj)
  have m0 := (((Fiber.Sym.left (mul_mem (neg_mem three) kk) a).add
    (Fiber.Sym.left kj b)).sub (Fiber.Sym.left kl c))
  have y0 := (((Fiber.Sym.left (neg_mem kk) b).add (Fiber.Sym.left kj c)).sub
    (Fiber.Sym.left (mul_mem three kl) d))
  have m1 := (((Fiber.Sym.left (mul_mem (mul_mem (neg_mem six) cf.km) cf.dk) (w 0 0)).add
    (Fiber.Sym.left lin (w 1 0))).sub (Fiber.Sym.left last (w 2 0)))
  have y1 := (((Fiber.Sym.left (mul_mem (mul_mem (neg_mem two) cf.km) cf.dk) (w 1 0)).add
    (Fiber.Sym.left lin (w 2 0))).sub (Fiber.Sym.left (mul_mem three last) (w 3 0)))
  have join {A B C D : K} (h : f.Sym 1 A B) (g : f.Sym 1 C D) (e : B = D) : f.W 1 (A-C) := by
    have t := (h.sub g).error
    rwa [e,sub_self,sub_zero] at t
  exact ⟨join m0 m1 x,join y0 y1 y⟩

end QSR.Integration.Ord.AxisField.Third
