import CombineForm30

/-! Bound the two contractions without invoking a weight hypothesis on
the derivative of the angular acceleration. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000

theorem combine_bound {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (d : Derivation ℂ F F) (A : Frame F Unit) (l : Lower F Unit 3)
    (v : Fiber d (A.k ()) (A.S ())) (hk : A.k () ≠ 0) (df : ∀ t, A.D t () = d (t ()))
    (a : A.a ∈ layer d (A.k ()) (A.S ()) 1) (b : A.b ∈ layer d (A.k ()) (A.S ()) 1)
    (rad : ∀ i, v.W 2 (l.rad i ())) (lng : ∀ i, v.W 2 (l.lng i ()))
    (vol : ∀ i, v.W 2 (l.vol i ())) :
    let P := solve A l
    let κ := A.k ()
    let J := A.S ()
    v.W 2 (d (-3*κ^2*P.t 0 () + 2*κ^2*J*P.t 1 () - (1/κ^2+κ^2*J^2)*P.t 2 ())) →
    v.W 2 (d (-κ^2*P.t 1 () + 2*κ^2*J*P.t 2 () - 3*(1/κ^2+κ^2*J^2)*P.t 3 ())) →
    v.W 2 (Cubic.M A P) ∧ v.W 2 (Cubic.Y A P) := by
  intro P κ J gm gy
  let L₀ := layer d κ J 0
  let L₁ := layer d κ J 1
  have lo : L₀ ≤ L₁ := layers_mono d κ J (show 0 ≤ 1 by decide)
  have two : (2:F) ∈ L₀ := by simpa using L₀.natCast_mem 2
  have three : (3:F) ∈ L₀ := by simpa using L₀.natCast_mem 3
  have wt (i : Fin 4) : v.W 2 (P.t i ()) :=
    (rad i).neg.div (L₁.natCast_mem 3)
  have wu := u_difference (v:=v) A l hk df a b wt lng
  have pair := pair_mem d κ J (le_refl 0)
  have kk : κ^2 ∈ L₀ := pow_mem pair.1 2
  have jj : J ∈ L₀ := pair.2
  have kkJ := mul_mem kk jj
  have b₀ := mul_mem (mul_mem two kk) jj
  have c₀ := add_mem (div_mem (one_mem L₀) kk) (mul_mem kk (pow_mem jj 2))
  have gm' := combine_derivative (mul_mem (neg_mem three) kk) b₀ c₀
    (wt 0) (wt 1) (wt 2) (wu 0) (wu 1) (wu 2) gm
  have gy' := combine_derivative (neg_mem kk) b₀ (mul_mem three c₀)
    (wt 1) (wt 2) (wt 3) (wu 1) (wu 2) (wu 3) gy
  obtain ⟨em,ey⟩ := combine_forms A l hk
  constructor
  · rw [em]
    exact (gm'.sub (Fiber.W.left (lo kk) (vol 0))).add
      ((Fiber.W.left (lo kkJ) (vol 1)).div (lo two))
  · rw [ey]
    exact (gy'.sub ((Fiber.W.left (lo kk) (vol 1)).div (lo two))).add
      (Fiber.W.left (lo kkJ) (vol 2))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem combine (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))
    (cf : Coeff h r) (lo : LowerBound h r f) (ds : f.W 1 (δ f.s))
    (gm : f.W 1 (GM h r)) (gy : f.W 1 (GY h r)) :
    f.W 2 (Cubic.M (fr h r) (p h r)) ∧ f.W 2 (Cubic.Y (fr h r) (p h r)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact combine_bound δ (fr h r) (g h r) f cf.hk (fun _ => rfl) cf.a cf.b
    lo.rad lo.lng lo.vol (rate1 h f ds gm) (rate1 h f ds gy)

end QSR.Integration.Ord.AxisField.Third
