import Tangent30

/-! Terms in the cubic tangent calculation without derivatives
of the quadratic position are at most affine. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.Tangent
open QSR.Projection QSR.Projection.Gauged
set_option maxHeartbeats 2500000
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F}

theorem nweights (x : Params F Unit) (w : Position F Unit 2)
    (f : Fiber d (x.k ()) (x.S ())) :
    let l := layer d (x.k ()) (x.S ()) 1
    x.a ∈ l → x.b ∈ l → x.K₀ ∈ l → x.τ () ∈ l →
    ((frame x).BX ()).2.1 ∈ l → ((frame x).BX ()).2.2 ∈ l →
    ((frame x).BY ()).2.1 ∈ l → ((frame x).BY ()).2.2 ∈ l →
    (∀ i, w.t i () ∈ l) → (∀ i, f.W 1 (w.u i ())) →
    (∀ i, f.W 1 (w.v i ())) → f.W 1 (w.h ()) →
    f.W 1 (n0 x w ()) ∧ f.W 1 (n1 x w ()) ∧ f.W 1 (n2 x w ()) ∧ f.W 1 (n3 x w ()) := by
  intro l a b K T ux vx wy zy t u v H
  have ⟨k,j⟩ : x.k () ∈ l ∧ x.S () ∈ l := pair_mem d _ _ (show 0 ≤ 1 by decide)
  have kj := mul_mem k j
  have two : (2:F) ∈ l := by simpa using l.natCast_mem 2
  have Ux : U x () ∈ l := ux
  have V : Vx x () ∈ l := sub_mem vx (mul_mem b k)
  have Y : W x () ∈ l := add_mem wy (div_mem a k)
  have Zx : Z x () ∈ l := add_mem zy (mul_mem a kj)
  have v1 := add_mem V (mul_mem b k)
  have w1 := sub_mem Y (div_mem a k)
  have z1 := sub_mem Zx (mul_mem a kj)
  have kt (i) : f.W 1 (x.k () * w.t i ()) := Fiber.W.of_mem (mul_mem k (t i))
  have c0 := ((Fiber.W.left T (u 0)).add (Fiber.W.of_mem V)).add (Fiber.W.left b (v 0))
  have c1 := (((Fiber.W.left T (u 1)).add (Fiber.W.of_mem Zx)).add
    (Fiber.W.left (mul_mem two b) (v 1))).sub (Fiber.W.left (mul_mem two a) H)
  have c2 := (Fiber.W.left T (u 2)).sub (Fiber.W.left a (v 0))
  have q0 := (((kt 0).sub (Fiber.W.left T H)).add (Fiber.W.of_mem Ux)).add (Fiber.W.left b (u 1))
  have q1 := ((((kt 1).sub (Fiber.W.left T (v 0))).add (Fiber.W.of_mem Y)).add
    (Fiber.W.left (mul_mem two b) (u 2))).sub (Fiber.W.left (mul_mem two a) (u 0))
  have q2 := ((kt 2).sub (Fiber.W.left T (v 1))).sub (Fiber.W.left a (u 1))
  have du (i) (z : F) (hz : f.W 1 z) :=
    Fiber.W.left two ((Fiber.W.left Ux (u i)).add (Fiber.W.left v1 hz))
  have dw (i) (z : F) (hz : f.W 1 z) :=
    Fiber.W.left two ((Fiber.W.left w1 (u i)).add (Fiber.W.left z1 hz))
  exact ⟨((q0.div k).add (Fiber.W.left kj c0)).add (du 0 _ H),
    (((((q1.div k).add (Fiber.W.left kj c1)).add (Fiber.W.left k c0)).add
      (du 1 _ (v 0))).add (dw 0 _ H)).sub (Fiber.W.of_mem (div_mem K two)),
    ((((q2.div k).add (Fiber.W.left kj c2)).add (Fiber.W.left k c1)).add
      (du 2 _ (v 1))).add (dw 1 _ (v 0)),
    (Fiber.W.left k c2).add (dw 2 _ (v 1))⟩

end QSR.Integration.Ord.AxisField.Third.Tangent
