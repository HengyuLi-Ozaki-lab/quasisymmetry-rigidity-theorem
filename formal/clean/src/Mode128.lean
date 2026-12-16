import Assembly126
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}


noncomputable def tail128 {F : Type*} [Field F] (x z : F) : F :=
  (7+38*x)*z+6*x+19*x^2+12*x^3

def Expansion128 (O : ValuationSubring K) (ρ G Z S : K) (t μ : ResidueField O) : Prop :=
  ∃ d : K, d ∈ intrinsic h ∧ d ∈ O ∧ ρ*δ d/G ∈ O ∧
    Reduces O ((S-d*G/Z)/G^2) (tail128 t (1/μ))

variable {ρ G Z S x z : K} {t μ a b : ResidueField O}

theorem tailFlow128 (co : ConstantsIn O) (p : Flow124 h O ρ G x t a)
    (q : Flow124 h O ρ G z μ b) :
    ∃ u, Flow124 h O ρ G (tail128 x z) (tail128 t μ) u := by
  have n := nat124 h co ρ G
  have f := ((n 7).add ((n 38).mul p)).mul q
  have g := p.mul ((n 6).add (p.mul ((n 19).add ((n 12).mul p))))
  have r := f.add g
  norm_num only [Nat.cast_ofNat] at r
  have ex {z' : K} {r d : ResidueField O} (l : Flow124 h O ρ G z' r d) :
      ∃ d, Flow124 h O ρ G z' r d := ⟨d,l⟩
  unfold tail128
  convert ex r using 3 <;> ring

theorem mode128 {O : ValuationSubring K} {ρ Z G d : K} {s : ResidueField O}
    (ng : G ≠ 0) (nz : Z ≠ 0) (cl : ρ*δ Z=Z)
    (iz : Reduces O (1/Z) 0) (dg : Reduces O ((ρ*δ G-G)/G^2) s)
    (ad : d ∈ O) (bd : ρ*δ d/G ∈ O) :
    Reduces O (ρ*δ (d*G/Z)/G^2) 0 := by
  have r := ((Reduces.self (⟨_,bd⟩:O)).add ((Reduces.self (⟨_,ad⟩:O)).mul dg)).mul iz
  rw [mul_zero] at r
  have id : ρ*δ (d*G/Z)/G^2 = (ρ*δ d/G+d*((ρ*δ G-G)/G^2))*(1/Z) := by
    rw [deriv_div δ _ _ nz, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp
    linear_combination -(d*G^4*Z)*cl
  rw [id]
  exact r

end QSR.Integration.Ord.AxisField.Lower

