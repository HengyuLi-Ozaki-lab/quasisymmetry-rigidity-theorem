import Assembly47

/-! Cancellation for the highest terms at fixed first jet. Every identity is polynomial,
so specialization can take place even at isotropic or zero vectors. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast

variable {F : Type*} [CommRing F]

noncomputable def inner2 (u v : F × F) : F := u.1 * v.1 + u.2 * v.2

noncomputable def wedge2 (u v : F × F) : F := u.1 * v.2 - u.2 * v.1

noncomputable def radial (u v w : F × F) : F := inner2 u w + inner2 v v

noncomputable def angular (u v w p : F × F) : F := wedge2 u p + wedge2 v w

noncomputable def hidden (v w p : F × F) : F := inner2 v p + inner2 w w

noncomputable def radial1 (u v w p : F × F) : F := inner2 u p + 3 * inner2 v w

noncomputable def radial2 (u v w p q : F × F) : F := inner2 u q + 4 * inner2 v p + 3 * inner2 w w

noncomputable def angular1 (u v p q : F × F) : F := wedge2 u q + 2 * wedge2 v p

noncomputable def hidden1 (v w p q : F × F) : F := inner2 v q + 3 * inner2 w p

set_option maxHeartbeats 1400000 in
theorem hidden_balance (u v w p q : F × F) :
    inner2 u u * hidden1 v w p q + 6 * inner2 u v * hidden v w p =
      inner2 u v * radial2 u v w p q + wedge2 u v * angular1 u v p q +
      (3 * inner2 u w + 2 * inner2 v v) * radial1 u v w p +
      3 * wedge2 u w * angular u v w p - 6 * inner2 v w * radial u v w := by
  unfold hidden1 hidden radial2 angular1 radial1 angular radial inner2 wedge2
  ring

variable {A : Type*} [CommRing A] [Algebra A F] (d : Derivation A F F)
    {u v w p q : F × F}

noncomputable def next2 (x : F × F) : F × F := (d x.1, d x.2)

theorem leading_derivatives (hu : next2 d u = v) (hv : next2 d v = w)
    (hw : next2 d w = p) (hp : next2 d p = q) :
    d (radial u v w) = radial1 u v w p ∧
    d (d (radial u v w)) = radial2 u v w p q ∧
    d (angular u v w p) = angular1 u v p q ∧
    d (hidden v w p) = hidden1 v w p q := by
  subst q p w v
  simp only [radial,radial1,radial2,angular,angular1,hidden,hidden1,inner2,wedge2,
    next2,map_add,map_sub,Derivation.leibniz,smul_eq_mul]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem hidden_differential (hu : next2 d u = v) (hv : next2 d v = w)
    (hw : next2 d w = p) (hp : next2 d p = q) :
    inner2 u u * d (hidden v w p) + 6 * inner2 u v * hidden v w p =
      inner2 u v * d (d (radial u v w)) + wedge2 u v * d (angular u v w p) +
      (3 * inner2 u w + 2 * inner2 v v) * d (radial u v w) +
      3 * wedge2 u w * angular u v w p - 6 * inner2 v w * radial u v w := by
  obtain ⟨r,rr,h,g⟩ := leading_derivatives d hu hv hw hp
  rw [rr,r,h,g]
  exact hidden_balance u v w p q

end QSR.Integration.Ord.AxisField.Fast
