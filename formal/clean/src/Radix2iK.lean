import JointCases146

noncomputable section
namespace QSR.Integration.RankI
open Polynomial

noncomputable def radix : ℤ := (2 : ℤ)^384

noncomputable def weight2iK (q : ℤ[X]) : ℕ :=
  ∑ i ∈ q.support, (q.coeff i).natAbs

/-- Two evaluations of one integer polynomial, with an explicit bound on
the sum of the absolute values of its coefficients. -/
noncomputable def Lift {F : Type*} [Field F] (p : F) (b : ℕ) (n : ℤ) (x : F) : Prop :=
  ∃ q : ℤ[X], weight2iK q ≤ b ∧ q.eval radix = n ∧ q.eval₂ (Int.castRingHom F) p = x

end QSR.Integration.RankI
