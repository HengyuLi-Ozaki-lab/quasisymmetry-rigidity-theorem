import Assembly30

/-! Individual degree-three coefficients after the derivative bound for
the angular acceleration. The two remainder estimates are independent of
the degree-three curl equations and do not use the pure X³ component. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000

section Algebra
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {κ J : F}

private theorem tail_core (v : Fiber d κ J) (P : Position F Unit 3)
    (wt : ∀ i, v.W 2 (P.t i ())) (wu : ∀ i, v.W 3 (P.u i ()))
    (wv : ∀ i, v.W 3 (P.v i ())) {x : F × F × F}
    (hx : x.1 ∈ layer d κ J 1 ∧ x.2.1 ∈ layer d κ J 1 ∧ x.2.2 ∈ layer d κ J 1)
    (i : Fin 3) : v.W 3 (Cubic.tailPair P i x) :=
  ((Fiber.W.left hx.1 ((wt i.succ).up (by decide))).add
    (Fiber.W.left hx.2.1 (wu i.succ))).add (Fiber.W.left hx.2.2 (wv i))

private theorem component_core [CharZero F] (D : Derivation ℂ F F) (A : Frame F Unit)
    (l : Lower F Unit 3) (v : Fiber D (A.k ()) (A.S ()))
    (df : ∀ t, A.D t () = D (t ())) (hk : A.k () ≠ 0)
    (km : A.k () ∈ layer D (A.k ()) (A.S ()) 1)
    (jm : A.S () ∈ layer D (A.k ()) (A.S ()) 1)
    (dk : D (A.k ()) ∈ layer D (A.k ()) (A.S ()) 1)
    (dj : D (A.S ()) ∈ layer D (A.k ()) (A.S ()) 1)
    (tau : A.τ () ∈ layer D (A.k ()) (A.S ()) 1)
    (a : A.a ∈ layer D (A.k ()) (A.S ()) 1)
    (b : A.b ∈ layer D (A.k ()) (A.S ()) 1)
    (bx : (A.BX ()).1 ∈ layer D (A.k ()) (A.S ()) 1 ∧
      (A.BX ()).2.1 ∈ layer D (A.k ()) (A.S ()) 1 ∧ (A.BX ()).2.2 ∈ layer D (A.k ()) (A.S ()) 1)
    (byc : (A.BY ()).1 ∈ layer D (A.k ()) (A.S ()) 1 ∧
      (A.BY ()).2.1 ∈ layer D (A.k ()) (A.S ()) 1 ∧ (A.BY ()).2.2 ∈ layer D (A.k ()) (A.S ()) 1)
    (rad : ∀ i, v.W 2 (l.rad i ())) (lng : ∀ i, v.W 2 (l.lng i ()))
    (vol : ∀ i, v.W 2 (l.vol i ())) (rot : ∀ i, v.W 3 (l.rot i ()))
    (ds : v.W 1 (D v.s)) (dl : v.W 3 (D v.ell)) :
    let P := solve A l
    (∀ i, v.W 2 (P.t i ())) ∧ (∀ i, v.W 3 (P.u i ())) ∧ (∀ i, v.W 3 (P.v i ())) ∧
      v.W 3 (Cubic.E D A l P) ∧ v.W 3 (Cubic.Y0 D A l P) := by
  intro P
  let E := layer D (A.k ()) (A.S ()) 1
  have two : (2:F) ∈ E := by simpa using E.natCast_mem 2
  have three : (3:F) ∈ E := by simpa using E.natCast_mem 3
  have wt (i : Fin 4) : v.W 2 (P.t i ()) := (rad i).neg.div (E.natCast_mem 3)
  have wu (i : Fin 4) : v.W 3 (P.u i ()) := by
    have diff := u_difference (v:=v) A l hk df a b wt lng i
    have eq : A.k () * P.u i () - D (P.t i ()) + D (P.t i ()) = A.k () * P.u i () :=
      sub_add_cancel _ _
    have k3 : v.W 3 (A.k () * P.u i ()) :=
      eq ▸ ((diff.up (by decide : 2 ≤ 3)).add ((wt i).rate ds dl))
    simpa only [mul_div_cancel_left₀ _ hk] using k3.div km
  have wv (i : Fin 3) : v.W 3 (P.v i ()) := by
    have step := E.natCast_mem i.val
    have inc := add_mem step (one_mem E)
    have areaW : v.W 3 (area A P.u i ()) :=
      Fiber.W.left km ((Fiber.W.left (sub_mem (E.natCast_mem 3) step) (wu i.castSucc)).sub
        (Fiber.W.left (mul_mem jm inc) (wu i.succ)))
    exact ((((vol i).up (by decide : 2 ≤ 3)).add areaW).neg.right km).div inc
  refine ⟨wt,wu,wv,?_,?_⟩
  · have s0 := (((rot 1).div two).add (Fiber.W.left km
      ((Fiber.W.left tau (wu 1)).add (Fiber.W.left (mul_mem two b) (wv 1))))).sub
        (tail_core v P wt wu wv byc 0)
    have s1 := ((((Fiber.W.left km ((wt 2).up (by decide : 2 ≤ 3))).sub
      (Fiber.W.left tau (wv 1))).add (Fiber.W.left (mul_mem three b) (wu 3))).sub
      (Fiber.W.left (mul_mem two a) (wu 1))).div km
    have s2 := Fiber.W.left (mul_mem km jm) (((Fiber.W.left tau (wu 2)).add
      (Fiber.W.left (mul_mem three b) (wv 2))).sub (Fiber.W.left (mul_mem two a) (wv 0)))
    exact (((((s0.add (tail_core v P wt wu wv bx 1)).sub s1).sub s2).sub
      (Fiber.W.left dk (wv 0))).sub (((wu 2).right dk).div (pow_mem km 2))).add
      (Fiber.W.left (add_mem (mul_mem dk jm) (mul_mem km dj)) (wv 1))
  · have s0 := ((rot 2).add (Fiber.W.left km (((Fiber.W.left tau (wu 2)).add
      (Fiber.W.left (mul_mem three b) (wv 2))).sub (Fiber.W.left (mul_mem two a) (wv 0))))).sub
        (tail_core v P wt wu wv byc 1)
    have s1 := (((Fiber.W.left km ((wt 3).up (by decide : 2 ≤ 3))).sub
      (Fiber.W.left tau (wv 2))).sub (Fiber.W.left a (wu 2))).div km
    have s2 := Fiber.W.left (mul_mem km jm)
      ((Fiber.W.left tau (wu 3)).sub (Fiber.W.left a (wv 1)))
    have s3 := Fiber.W.left three (((tail_core v P wt wu wv bx 2).sub s1).sub s2)
    exact (((s0.add s3).sub (Fiber.W.left dk (wv 1))).sub
      (((Fiber.W.left three (wu 3)).right dk).div (pow_mem km 2))).add
      (Fiber.W.left (mul_mem three (add_mem (mul_mem dk jm) (mul_mem km dj))) (wv 2))

end Algebra

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem components (cf : Coeff h r) (lo : LowerBound h r f)
    (ds : f.W 1 (δ f.s)) (dl : f.W 3 (δ f.ell)) :
    (∀ i, f.W 2 ((p h r).t i ())) ∧ (∀ i, f.W 3 ((p h r).u i ())) ∧
    (∀ i, f.W 3 ((p h r).v i ())) ∧ f.W 3 (Cubic.E δ (fr h r) (g h r) (p h r)) ∧
    f.W 3 (Cubic.Y0 δ (fr h r) (g h r) (p h r)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact component_core δ (fr h r) (g h r) f (fun _ => rfl) cf.hk cf.km cf.jm cf.dk
    cf.dj cf.tau cf.a cf.b cf.bx cf.bym lo.rad lo.lng lo.vol lo.rot ds dl

end QSR.Integration.Ord.AxisField.Third
