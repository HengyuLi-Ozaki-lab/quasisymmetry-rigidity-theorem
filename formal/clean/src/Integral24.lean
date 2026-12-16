import Square24

/-! A strictly signed coefficient suffices. Neither the sign nor the
nonvanishing of the pressure derivative along B is assumed. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet MeasureTheory Set
set_option maxHeartbeats 1600000

variable {L : Set V} {φ G v z e b X : Scalar} {M h d σ c : ℝ}

def factorZ (d h c M : ℝ) := 2*c + 2*M^2 * factorG d h c M

theorem comparison_integral (k : IsCompact L) (hp : ∀ x ∈ L, 0 ≤ φ x)
    (cf : ContinuousOn φ L) (cg : ContinuousOn G L) (cv : ContinuousOn v L)
    (cz : ContinuousOn z L) (ce : ContinuousOn e L) (cx : ContinuousOn X L)
    (hd : 0 < d) (hh : 0 < h) (hs : σ = 1 ∨ σ = -1)
    (pair : ∀ x ∈ L, d ≤ σ*b x ∧ |b x| ≤ M ∧ e x ^ 2 ≤ M * X x ^ 2)
    (amp : ∀ x ∈ L, (z x + b x * G x)^2 ≤ c * X x ^ 2)
    (vel : (∫ x in L, φ x * v x ^ 2) ≤ h * ∫ x in L, φ x * G x ^ 2)
    (ibp : (∫ x in L, φ x * (z x * G x + v x * e x)) = 0) :
    (∫ x in L, φ x * z x ^ 2) ≤ factorZ d h c M * ∫ x in L, φ x * X x ^ 2 := by
  have ok (a : Scalar) (ha : ContinuousOn a L) :
      IntegrableOn (fun x => φ x * a x ^ 2) L volume :=
    (cf.mul (ha.pow 2)).integrableOn_compact k
  have ij : IntegrableOn (fun x => φ x * (z x * G x + v x * e x)) L volume :=
    (cf.mul ((cz.mul cg).add (cv.mul ce))).integrableOn_compact k
  have aux : (∫ x in L, φ x * G x ^ 2) ≤ factorG d h c M * ∫ x in L, φ x * X x ^ 2 := by
    apply close_square (σ:=σ) hd hh vel ibp
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((ok _ cg).const_mul _) (ij.const_mul _),
      ← integral_add ((ok _ cx).const_mul _) ((ok _ cv).const_mul _)]
    refine setIntegral_mono_on (((ok _ cg).const_mul _).add (ij.const_mul _))
      (((ok _ cx).const_mul _).add ((ok _ cv).const_mul _)) k.measurableSet ?_
    intro x hx
    obtain ⟨a,_,de⟩ := pair x hx
    have pt := signed_square (v:=v x) hd hh hs a (amp x hx) de
    linarith only [mul_le_mul_of_nonneg_left pt (hp x hx)]
  unfold factorZ
  rw [add_mul,mul_assoc (2*M^2)]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left aux
    (show 0 ≤ 2*M^2 by positivity)) _)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((ok _ cx).const_mul _) ((ok _ cg).const_mul _)]
  refine setIntegral_mono_on (ok _ cz)
    (((ok _ cx).const_mul _).add ((ok _ cg).const_mul _)) k.measurableSet ?_
  intro x hx
  have pt := recover_square (pair x hx).2.1 (amp x hx)
  linarith only [mul_le_mul_of_nonneg_left pt (hp x hx)]

end QSR.DC.Rate
