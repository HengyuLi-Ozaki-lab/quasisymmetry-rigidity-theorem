import AssemblyW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {μ : K}

def FW1g := IntermediateField.adjoin ℂ (Set.range ![W h])

theorem baseW1g :
    Positions h =
      (IntermediateField.adjoin (IntermediateField.adjoin ℂ (Set.range ![W h]))
        {(k h)⁻¹}).restrictScalars ℂ := by
  let E := IntermediateField.adjoin ℂ (Set.range ![W h])
  let S := IntermediateField.adjoin E {(k h)⁻¹}
  have gen (i : Fin 1) : ![W h] i ∈ E :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  have em : E ≤ S.restrictScalars ℂ :=
    fun z hz => S.algebraMap_mem (⟨z,hz⟩ : E)
  obtain ⟨hk,hw⟩ := positions_mem h
  have el : E ≤ Positions h := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hw
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · have ht : (k h)⁻¹ ∈ S := IntermediateField.mem_adjoin_simple_self _ _
      have v := S.inv_mem ht
      rw [inv_inv] at v
      exact v
    · exact em (gen 0)
  · intro z hz
    obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=(k h)⁻¹) z).mp hz
    exact div_mem (eval_in el (inv_mem hk) p) (eval_in el (inv_mem hk) q)

theorem regularW1g
    (cin : ∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h]), x ∈ O)
    (small : Reduces O (k h)⁻¹ 0) (hu : U h ∈ O) : δ (W h) ∈ O := by
  let E := IntermediateField.adjoin ℂ (Set.range ![W h])
  have gen (i : Fin 1) : ![W h] i ∈ O :=
    cin _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let l := algebraMap ℂ K (m.lam:ℂ)
  have ha : a ∈ O.toSubring := cin _ (E.algebraMap_mem _)
  have hb : b ∈ O.toSubring := cin _ (E.algebraMap_mem _)
  have hl : l ∈ O.toSubring := cin _ (E.algebraMap_mem _)
  have ik := Fast.as_member small
  have two : (2:K) ∈ O.toSubring := natCast_mem O.toSubring 2
  have eq : δ (W h) = a*l*((k h)⁻¹)^2 - a^2*((k h)⁻¹)^4 - 2*U h - W h^2 - a*b := by
    rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
    exact eq_sub_of_add_eq (eq_sub_of_add_eq (shear_law h))
  rw [eq]
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.sub_mem
    (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem ha hl) (O.pow_mem ik 2))
      (O.toSubring.mul_mem (O.pow_mem ha 2) (O.pow_mem ik 4)))
    (O.toSubring.mul_mem two hu)) (O.pow_mem (gen 0) 2)) (O.toSubring.mul_mem ha hb)

theorem logBoundW1g
    (cin : ∀ x ∈ IntermediateField.adjoin ℂ (Set.range ![W h]), x ∈ O)
    (small : Reduces O (k h)⁻¹ 0) (hm : μ ∈ O) (hx : μ*X h ∈ O)
    (hu : U h ∈ O)
    (fin : FiniteOver (intrinsic h) (Positions h)) : LogW1e h O μ := by
  refine finite_extension67 (D:=δ) (k h)⁻¹ cin (inv_ne_zero (inc_ne (curvature_nonzero h)))
    small ?dt ?de (baseW1g h) fin
  case de =>
    intro z hz
    refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => μ*δ x ∈ O)
      ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact O.toSubring.mul_mem hm (regularW1g h cin small hu)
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
    have e : μ*δ ((k h)⁻¹)/(k h)⁻¹ = -(μ*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [e]
    exact O.toSubring.neg_mem hx

theorem baseStillW1g {η : K}
    (base : ∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h]), z ∈ O)
    (dw : Reduces O (η*δ (W h)) 0) :
    ∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h]), Reduces O (η*δ z) 0 := by
  have zeroMul {x y : K} (mx : x ∈ O) (sy : Reduces O y 0) : Reduces O (x*y) 0 := by
    simpa only [mul_zero] using (Reduces.self (⟨x,mx⟩ : O)).mul sy
  intro z hz
  refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => Reduces O (η*δ x) 0)
    ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    exact dw
  · intro a
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  · intro x y _ _ dx dy
    rw [Derivation.map_add,mul_add]
    simpa only [zero_add] using dx.add dy
  · intro x ex dx
    have n := zeroMul (O.pow_mem (base _ (inv_mem ex)) 2) dx
    rw [show η*δ (x⁻¹) = -(x⁻¹^2*(η*δ x)) by
      rw [Derivation.leibniz_inv,smul_eq_mul]
      ring]
    simpa only [neg_zero] using n.neg
  · intro x y ex ey dx dy
    rw [show η*δ (x*y) = x*(η*δ y) + y*(η*δ x) by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring]
    simpa only [zero_add] using (zeroMul (base _ ex) dy).add (zeroMul (base _ ey) dx)


theorem stillW1g (fin : FiniteOver (intrinsic h) (Positions h))
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (lg : LogW1e h O μ) (dw : Reduces O (μ*δ (W h)) 0) :
    Still75 h O μ := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have de := baseStillW1g h base dw
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have rat := integral_rat75 (D:=δ) co fin.1 base (inv_ne_zero nk) st (baseW1g h) de lg
  exact integral_alg75 (D:=δ) co fin.1 fin.2.1 rat lg

end QSR.Integration.Ord.AxisField.Lower
