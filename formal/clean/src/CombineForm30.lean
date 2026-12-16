import Terms30

/-! At transverse degree three, both binormal contractions use the same
tangential coefficients as GM and GY, evaluated on k times the normal
column. The only extra terms are the volume coefficients. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Projection
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2050000

variable {F : Type} [Field F]

theorem combine_forms [CharZero F] (A : Frame F Unit) (l : Lower F Unit 3)
    (hk : A.k () ≠ 0) :
    let P := solve A l
    let κ := A.k ()
    let J := A.S ()
    let v := fun i : Fin 4 => κ * P.u i ()
    Cubic.M A P =
      (-3*κ^2*v 0 + 2*κ^2*J*v 1 - (1/κ^2+κ^2*J^2)*v 2) -
      κ^2*l.vol 0 () + κ^2*J*l.vol 1 ()/2 ∧
    Cubic.Y A P =
      (-κ^2*v 1 + 2*κ^2*J*v 2 - 3*(1/κ^2+κ^2*J^2)*v 3) -
      κ^2*l.vol 1 ()/2 + κ^2*J*l.vol 2 () := by
  intro P κ J v
  have ev (i : Fin 3) :
      P.v i () = -(l.vol i () + area A P.u i ()) * A.k () / ((i.val:F)+1) := rfl
  constructor
  · rw [Cubic.M,ev,ev]
    norm_num [area,v,κ,J]
    field_simp
    ring!
  · rw [Cubic.Y,ev,ev]
    norm_num [area,v,κ,J]
    field_simp
    ring!

variable [Algebra ℂ F] {d : Derivation ℂ F F} {κ J : F} {v : Fiber d κ J}

theorem combine_slot {a x y : F} (ha : a ∈ layer d κ J 0) (hx : v.W 2 x)
    (hy : v.W 2 (y-d x)) : v.W 2 (a*y-d (a*x)) := by
  have eq : a*y-d (a*x) = a*(y-d x) - x*d a := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [eq]
  exact (Fiber.W.left (layers_mono d κ J (show 0 ≤ 1 by decide) ha) hy).sub
    (hx.right (deriv_layer d κ J ha))

theorem combine_derivative {a b c x y z u v₁ w : F}
    (ha : a ∈ layer d κ J 0) (hb : b ∈ layer d κ J 0) (hc : c ∈ layer d κ J 0)
    (hx : v.W 2 x) (hy : v.W 2 y) (hz : v.W 2 z)
    (hu : v.W 2 (u-d x)) (hv : v.W 2 (v₁-d y)) (hw : v.W 2 (w-d z))
    (hd : v.W 2 (d (a*x+b*y-c*z))) : v.W 2 (a*u+b*v₁-c*w) := by
  have eq : a*u+b*v₁-c*w = d (a*x+b*y-c*z) +
      ((a*u-d (a*x))+(b*v₁-d (b*y))-(c*w-d (c*z))) := by
    rw [map_sub,Derivation.map_add]
    ring
  rw [eq]
  exact hd.add (((combine_slot ha hx hu).add (combine_slot hb hy hv)).sub (combine_slot hc hz hw))

theorem spin_weight (A : Frame F Unit) (T : Form F Unit 3)
    (a : A.a ∈ layer d κ J 1) (b : A.b ∈ layer d κ J 1)
    (wt : ∀ i, v.W 2 (T i ())) (i : ℕ) :
    v.W 2 (spin A 3 (atY T) i ()) := by
  have tv (j : ℕ) : v.W 2 (atY T j ()) := by
    unfold atY
    split
    · exact wt _
    · exact Fiber.W.of_mem (zero_mem (layer d κ J 1))
  have n (j : ℕ) : (j:F) ∈ layer d κ J 1 := (layer d κ J 1).natCast_mem _
  unfold spin
  refine (Fiber.W.left (mul_mem b (add_mem (n i) (one_mem _))) (tv _)).sub ?_
  split
  · exact Fiber.W.of_mem (zero_mem _)
  · exact Fiber.W.left (mul_mem a (sub_mem (add_mem (n 3) (one_mem _)) (n i))) (tv _)

theorem u_difference [CharZero F] (A : Frame F Unit) (l : Lower F Unit 3)
    (hk : A.k () ≠ 0) (df : ∀ t, A.D t () = d (t ()))
    (a : A.a ∈ layer d κ J 1) (b : A.b ∈ layer d κ J 1)
    (wt : ∀ i, v.W 2 ((solve A l).t i ())) (wl : ∀ i, v.W 2 (l.lng i ())) (i : Fin 4) :
    v.W 2 (A.k () * (solve A l).u i () - d ((solve A l).t i ())) := by
  let P := solve A l
  have eq : A.k () * P.u i () - d (P.t i ()) =
      (l.lng i () + spin A 3 (atY P.t) i.val ())/2 := by
    have eu : P.u i () = (l.lng i ()+tangential A P.t i ())/(2*A.k ()) := rfl
    rw [eu,tangential,df]
    field_simp
    ring
  change v.W 2 (A.k () * P.u i () - d (P.t i ()))
  rw [eq]
  have two : (2:F) ∈ layer d κ J 1 := by simpa using (layer d κ J 1).natCast_mem 2
  exact ((wl i).add (spin_weight A P.t a b wt _)).div two

end QSR.Integration.Ord.AxisField.Third
