import Product96
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {O : ValuationSubring K}

theorem normalize96 {Z J D t η X W : K} {a b d γ u v q w : ResidueField O}
    [CharZero (ResidueField O)]
    (nt : t ≠ 0) (nZ : Z ≠ 0) (nJ : J ≠ 0) (fac : Z*J = D)
    (nb : b ≠ 0) (na : a ≠ 0)
    (sx : Reduces O (η*X) 0) (sm : Reduces O η 0) (hw : Reduces O W w)
    (reg : η*δ D/D ∈ O) (rZ : Reduces O (t^2*Z) (2*(2*a/b)))
    (r₁ : Reduces O (η*δ Z/Z) d) (s₁ : Reduces O (η*δ J/J) u)
    (r₂ : Reduces O (η^2*δ (δ Z)/Z) v) (s₂ : Reduces O (η^2*δ (δ J)/J) q)
    (rg : Reduces O (η/(t^2*J)) γ)
    (fr : Reduces O (t^4 * η * (2*δ (δ D) - 4*X*δ D + 5*W*δ D))
        (-(4*a^2*(d/b)))) :
    2*(v+2*d*u+q)+a*d*γ=0 := by
  have w₁ := rZ.mul (weighted96 sx sm hw (prod96 nZ nJ fac r₁ s₁ r₂ s₂) reg)
  have w₂ := fr.mul rg
  have e : t^4*η*(2*δ (δ D) - 4*X*δ D + 5*W*δ D)*(η/(t^2*J)) =
      t^2*Z*(η/D*η*(2*δ (δ D) - 4*X*δ D + 5*W*δ D)) := by
    rw [← fac]
    field_simp
    ring
  rw [e] at w₂
  have key := w₁.unique w₂
  field_simp at key
  apply mul_left_cancel₀ na
  linear_combination key / 4

end QSR.Integration.Ord.AxisField.Lower
