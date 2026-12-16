import Remain51

/-! A single tangency obstruction after the G reduction on the finite chart. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

section Abstract
variable {F : Type} [Field F] [CharZero F]

noncomputable def polyG (v : F) := 4*v^4 - 17*v^3 + 27*v^2 + 3*v - 25
noncomputable def slopeG (v : F) := 16*v^3 - 51*v^2 + 54*v + 3

theorem nonzero_g_rate {R I P x y z : F} (a : RowP 1 R I)
    (b : RowDP 1 R I P) (g : RowG 1 R I P x y z) :
    polyG R = 0 ∧ slopeG R * (I+R-2*R^2) ≠ 0 := by
  have eq : polyG R = 0 := by
    simpa [polyG] using obstruction_g a b g
  refine ⟨eq,mul_ne_zero ?_ ?_⟩
  · intro zero
    unfold slopeG at zero
    unfold polyG at eq
    have bad : (26282008:F) = 0 := by
      linear_combination (278268*R^3-775083*R^2+741976*R+899011)*zero +
        (-1113072*R^2+1917693*R-943399)*eq
    norm_num at bad
  · intro zero
    unfold RowP at a
    unfold polyG at eq
    have bad : (2320:F) = 0 := by
      linear_combination (-1228*R^3+3559*R^2-3614*R-5591)*(a-zero)+(921*R-1211)*eq
    norm_num at bad
end Abstract

variable (h : Ready u m) {O : ValuationSubring K}

noncomputable def accel := normJet h 1 2 (k h) / k h

theorem accel_deriv (nz : X h ≠ 0) :
    (X h)⁻¹ * δ (accel h) =
      normJet h 1 3 (k h) / k h + accel h - 2*accel h^2 := by
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h) ≠ 0 := fun e => nz (by unfold X;rw [e,zero_div])
  change (X h)⁻¹ * δ (((X h)⁻¹)^2*1^1*δ (δ (k h)) / k h) =
    ((X h)⁻¹)^3*1^2*δ (δ (δ (k h))) / k h +
    ((X h)⁻¹)^2*1^1*δ (δ (k h)) / k h - 2*(((X h)⁻¹)^2*1^1*δ (δ (k h)) / k h)^2
  simp only [one_pow,mul_one,deriv_div δ _ _ kn,Derivation.leibniz,
    Derivation.leibniz_pow,Derivation.leibniz_inv,smul_eq_mul]
  unfold X
  rw [deriv_div δ _ _ kn]
  norm_num
  field_simp (disch := norm_num [kn,dk]) [kn,dk]
  ring

theorem poly_deriv (v : K) : δ (polyG v) = slopeG v * δ v := by
  have n (i : ℕ) : δ (i:K) = 0 := by
    simpa only [map_natCast] using δ.map_algebraMap (i:ℂ)
  have dc (i : K) (j : ℕ) (a : i = (j:K)) : δ i = 0 := a.symm ▸ n j
  simp only [polyG,slopeG,map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,dc 4 4 (by norm_num),dc 17 17 (by norm_num),dc 27 27 (by norm_num),
    dc 3 3 (by norm_num),dc 25 25 (by norm_num)]
  norm_num
  ring

theorem tangent_failure {R I P x y z : ResidueField O}
    (base : ∀ a ∈ Coefficients h, a ∈ O) (out : X h ∉ O)
    (jet : CurvJet h (1:O) 2 R) (hi : CurvJet h (1:O) 3 I)
    (a : RowP 1 R I) (b : RowDP 1 R I P) (g : RowG 1 R I P x y z) :
    Reduces O (polyG (accel h)) 0 ∧
    ¬ Reduces O ((X h)⁻¹ * δ (polyG (accel h))) 0 := by
  letI : CharZero (ResidueField O) := residue_charZero base
  have nz : X h ≠ 0 := by rintro h0;exact out (h0.symm ▸ O.zero_mem)
  have v : Reduces O (accel h) R := jet
  have i : Reduces O (normJet h 1 3 (k h) / k h) I := hi
  have n (j : ℕ) : Reduces O (j:K) (j:ResidueField O) :=
    ⟨j,by simp,by simp⟩
  obtain ⟨eq,ne⟩ := nonzero_g_rate a b g
  have pv : Reduces O (polyG (accel h)) (polyG R) := by
    unfold polyG
    convert (((((n 4).mul (v.pow 4)).sub ((n 17).mul (v.pow 3))).add
      ((n 27).mul (v.pow 2))).add ((n 3).mul v)).sub (n 25) using 1
  have sv : Reduces O (slopeG (accel h)) (slopeG R) := by
    unfold slopeG
    convert ((((n 16).mul (v.pow 3)).sub ((n 51).mul (v.pow 2))).add
      ((n 54).mul v)).add (n 3) using 1
  rw [eq] at pv
  refine ⟨pv,fun zero => ne (Reduces.unique ?_ zero)⟩
  rw [poly_deriv,mul_left_comm,accel_deriv h nz]
  exact sv.mul ((i.add v).sub ((n 2).mul (v.pow 2)))

end QSR.Integration.Ord.AxisField.Lower
