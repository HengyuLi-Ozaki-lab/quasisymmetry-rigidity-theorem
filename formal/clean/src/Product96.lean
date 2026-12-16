import Assembly95
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {η D Z J : K}

theorem prod96 {d u v t : ResidueField O}
    (nZ : Z ≠ 0) (nJ : J ≠ 0) (fac : Z * J = D)
    (r₁ : Reduces O (η*δ Z/Z) d) (s₁ : Reduces O (η*δ J/J) u)
    (r₂ : Reduces O (η^2*δ (δ Z)/Z) v) (s₂ : Reduces O (η^2*δ (δ J)/J) t) :
    Reduces O (η^2*δ (δ D)/D) (v+2*d*u+t) := by
  subst D
  have n (j : ℕ) : Reduces O (j:K) j := ⟨(j:O),map_natCast O.subtype _,map_natCast _ _⟩
  have two : Reduces O (2:K) 2 := by simpa only [Nat.cast_ofNat] using n 2
  convert (r₂.add ((two.mul r₁).mul s₁)).add s₂ using 1
  simp only [Derivation.leibniz,smul_eq_mul,map_add]
  field_simp
  ring

theorem weighted96 {X W : K} {w R : ResidueField O}
    (sx : Reduces O (η*X) 0) (sm : Reduces O η 0) (hw : Reduces O W w)
    (rd : Reduces O (η^2*δ (δ D)/D) R)
    (reg : η*δ D/D ∈ O) :
    Reduces O (η / D * η * (2*δ (δ D)-4*X*δ D+5*W*δ D)) (2*R) := by
  have n (j : ℕ) : Reduces O (j:K) j := ⟨(j:O),map_natCast O.subtype _,map_natCast _ _⟩
  have log := Reduces.self (⟨_,reg⟩:O)
  have res := (((n 2).mul rd).sub (((n 4).mul sx).mul log)).add (((n 5).mul (sm.mul hw)).mul log)
  simp only [Nat.cast_ofNat,zero_mul,mul_zero,sub_zero,add_zero] at res
  convert res using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
