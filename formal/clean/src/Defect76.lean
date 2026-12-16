import Limit75

/-! At a stationary point a defect is either integral with flat scaled
derivatives through order three, or its inverse is small and the first
two logarithmic derivatives are fixed by a single residue. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def Defects76 (O : ValuationSubring K) (η F : K) : Prop :=
  (∃ z : ResidueField O, Reduces O F z ∧ Reduces O (η*δ F) 0 ∧
    Reduces O (η^2*δ (δ F)) 0 ∧ Reduces O (η^3*δ (δ (δ F))) 0) ∨
  (∃ ρ : ResidueField O, F ≠ 0 ∧ Reduces O F⁻¹ 0 ∧ Reduces O (η*δ F/F) ρ ∧
    Reduces O (η^2*δ (δ F)/F) (ρ*(ρ+2)) ∧ ρ+2 ≠ 0)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem defects76 (h : Ready u m) {O : ValuationSubring K} {η F : K}
    (co : ConstantsIn O) {b v : ResidueField O} (g : Tangent69 h O η)
    (fix : FrozenRate75 h O co η b v) (mf : F ∈ intrinsic h) :
    Defects76 O η F := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,_,still,d,_,slope⟩ := fix
  have m1 := intrinsic_stable h F mf
  by_cases mem : F ∈ O
  · left
    have h1 := still F mf mem
    have h2 : Reduces O (η^2 * δ (δ F)) 0 := by
      have h1' : Reduces O (η^1 * δ F) 0 := by rw [pow_one]; exact h1
      simpa only [mul_zero] using rate75 h g still d m1 1 h1'
    have h3 : Reduces O (η^3 * δ (δ (δ F))) 0 := by
      simpa only [mul_zero] using rate75 h g still d (intrinsic_stable h _ m1) 2 h2
    exact ⟨_,Reduces.self (⟨_,mem⟩ : O),h1,h2,h3⟩
  right
  have nz : F ≠ 0 := by rintro rfl; exact mem O.zero_mem
  obtain ⟨e,one,_,zero⟩ := pole_inverse mem
  have tiny : Reduces O F⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,zero⟩
  let ρ := residue O (⟨_,g.log F mf⟩ : O)
  have hρ : Reduces O (η*δ F/F) ρ := Reduces.self (⟨_,g.log F mf⟩ : O)
  refine ⟨ρ,nz,tiny,hρ,?_,?_⟩
  · have q := still _ (div_mem (mul_mem g.inside m1) mf) (g.log F mf)
    have eq : η^2*δ (δ F)/F = η*δ (η*δ F/F) + (η*δ F/F)*(η*δ F/F - δ η) := by
      rw [deriv_div δ _ _ nz,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    rw [eq]
    simpa only [zero_add,sub_neg_eq_add] using q.add (hρ.mul (hρ.sub d))
  · have inv : Reduces O (η * δ F⁻¹ / F⁻¹) (-ρ) := by
      have eq : η * δ F⁻¹ / F⁻¹ = -(η*δ F/F) := by
        rw [Derivation.leibniz_inv,smul_eq_mul]
        field_simp
        ring
      rw [eq]
      exact hρ.neg
    obtain ⟨n,j,hn,eq⟩ := slope _ (inv_mem mf) (inv_ne_zero nz) (as_member tiny) _ inv
    intro bad
    have eq0 : ((n*2+j : ℕ) : ResidueField O) = 0 := by
      push_cast
      linear_combination eq + (n:ResidueField O)*bad
    exact (show n*2+j ≠ 0 by omega) (Nat.cast_eq_zero.mp eq0)

end QSR.Integration.Ord.AxisField.Lower
