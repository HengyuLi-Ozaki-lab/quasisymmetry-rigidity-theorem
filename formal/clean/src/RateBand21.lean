import RateDefs21

/-! Conversion from the signed transversal to the original flux. -/
noncomputable section
namespace QSR.DC
open QSR.LocalJet QSR.Target QSR.RotationVariation QSR.TokamakMeridionalObstruction
open Set
variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x a o w : V} {α β s R r : ℝ}

theorem signed_j (B : Target.Field) (p ψ : Scalar) (w : V) (α : ℝ) (x : V) :
    act (signedNormal ψ w α) (totalPressure p B) x = orientation ψ w α * Rate.j B p ψ x := by
  unfold signedNormal Rate.j act
  rw [map_smul,smul_eq_mul]

theorem FrontBand.j_lower
    (front : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (small : r < R) (hx : x ∈ band Ω ψ w r) :
    |β| / 2 < |Rate.j B p ψ x| := by
  have h := (front.laws r small x hx).2.2.2.1
  rwa [signed_j,signed_abs] at h

theorem FrontBand.j_ne
    (front : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (small : r < R) (hx : x ∈ band Ω ψ w r) :
    Rate.j B p ψ x ≠ 0 :=
  abs_pos.mp ((half_pos (abs_pos.mpr front.transverse)).trans (front.j_lower small hx))

end QSR.DC
