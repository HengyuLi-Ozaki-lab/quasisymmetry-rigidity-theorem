import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

theorem shearIW1i (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) :
    δ (W h)+2*U h ∈ O := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have eq : δ (W h)+2*U h =
      (algebraMap ℂ K (m.a:ℂ))*(algebraMap ℂ K (m.lam:ℂ))*((k h)⁻¹)^2 -
      (algebraMap ℂ K (m.a:ℂ))^2*((k h)⁻¹)^4 - W h^2-q68 h := by
    rw [inv_pow,inv_pow,←div_eq_mul_inv,←div_eq_mul_inv]
    unfold q68
    linear_combination shear_law h
  rw [eq]
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem
    (O.toSubring.mul_mem (O.toSubring.mul_mem (co _) (co _)) (O.pow_mem (as_member st) 2))
    (O.toSubring.mul_mem (O.pow_mem (co _) 2) (O.pow_mem (as_member st) 4)))
    (O.pow_mem (base _ mw) 2)) (O.toSubring.mul_mem (co _) (co _))

theorem logBoundW1i
    (cin : ∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h]), x ∈ O)
    (small : Reduces O (k h)⁻¹ 0) (hm : η ∈ O) (hx : η*X h ∈ O)
    (hu : η * U h ∈ O)
    (fin : FiniteOver (intrinsic h) (Positions h)) : LogW1e h O η := by
  refine finite_extension67 (D:=δ) (k h)⁻¹ cin (inv_ne_zero (inc_ne (curvature_nonzero h)))
    small ?dt ?de (baseW1g h) fin
  case de =>
    intro z hz
    refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => η*δ x ∈ O)
      ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · change η*δ (W h)∈O
        have r := O.toSubring.sub_mem (O.toSubring.mul_mem hm (shearIW1i h cin small))
          (O.toSubring.mul_mem (show (2:K)∈O from natCast_mem O.toSubring 2) hu)
        rwa [mul_add,mul_left_comm η (2:K),add_sub_cancel_right] at r
    · intro a
      rw [Derivation.map_algebraMap,mul_zero]
      exact O.zero_mem
    · intro x y _ _ dx dy
      rw [Derivation.map_add,mul_add]
      exact O.toSubring.add_mem dx dy
    · intro x ex dx
      exact scale_inv (A:=O.toSubring) (cin _ (inv_mem ex)) dx
    · intro x y ex ey dx dy
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      convert O.toSubring.add_mem (O.toSubring.mul_mem (cin _ ex) dy)
        (O.toSubring.mul_mem (cin _ ey) dx) using 1
      ring
  case dt =>
    have nz : k h ≠ 0 := inc_ne (curvature_nonzero h)
    have e : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [e]
    exact O.toSubring.neg_mem hx

theorem baseW1i (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (te : Reduces O η 0) (su : Reduces O (η * U h) 0) :
    Reduces O (η * δ (W h)) 0 := by
  have a := smulW1f te (shearIW1i h base st)
  have t := ssubW1f a (smulW1f su (show (2:K)∈O from natCast_mem O.toSubring 2))
  convert t using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
