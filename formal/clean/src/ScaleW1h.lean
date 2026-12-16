import JointCases144
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

def ScaleW1h : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 → U h∈O →
    Reduces O (X h / (k h)^2) 0

theorem scaleW1h (r : Remaining) (rows : FieldRows h r) (poles : PoleW1g h) : ScaleW1h h := by
  intro O base st iu
  obtain ⟨_,cases⟩ := poles O base st iu
  rcases cases with ⟨reg,_⟩ | ⟨bad,hu,g,all,_⟩
  · rw [div_eq_mul_inv,←inv_pow,mul_comm]
    simpa only [zero_pow (by decide : 2≠0),zero_mul] using
      (st.pow 2).mul (Reduces.self (⟨_,reg⟩:O))
  let η := (X h)⁻¹
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have hw := Reduces.self (⟨_,base _ mw⟩:O)
  have nx : X h≠0 := by intro z;rw [z] at bad;exact bad O.zero_mem
  have p : η*X h=1 := inv_mul_cancel₀ nx
  have hx : Reduces O (η*X h) 1 := by rw [p];exact Reduces.one O
  by_cases cmp : η / (k h)⁻¹^2 ∈ O
  · let b := residue O (⟨_,cmp⟩:O)
    have hb : Reduces O (η / (k h)⁻¹^2) b := Reduces.self (⟨_,cmp⟩:O)
    have nb : b≠0 := by
      intro z
      rw [z] at hb
      exact one_ne_zero (hx.unique (not_fast71 h r rows co st g hw hu hb))
    have d := scale75 h co g all p hb nb
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    have mx := l (first_coords h).2.2.2
    have md := intrinsic_stable h _ mx
    have hd : Reduces O (η^2*δ (X h)) 2 := by
      simpa only [Nat.cast_one,mul_one] using rate75 h g all d mx 1 (by simpa only [pow_one] using hx :
        Reduces O (η^1*X h) 1)
    have hf : Reduces O (η^3*δ (δ (X h))) 8 := by
      have a := rate75 h g all d md 2 hd
      norm_num at a
      simpa only [η,inv_pow] using a
    obtain ⟨my,_,me,_⟩ := xy70 h g
    have hy := Reduces.self (⟨_,my⟩:O)
    have he := Reduces.self (⟨_,me⟩:O)
    have ne : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
    have t : Reduces O ((k h)⁻¹^2 / (k h)⁻¹^2) 1 := by rw [div_self ne];exact Reduces.one O
    have q := transfer70 h r co st g hw hu hx hy hd he hf rows ne t hb
    have na : putConstant co (mark.a:ℂ) ≠ 0 :=
      (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr mark.a_ne)
    exfalso
    apply mul_ne_zero (pow_ne_zero 2 na) (by norm_num : (8:ResidueField O) ≠ 0)
    linear_combination q
  · obtain ⟨z,one,_,sm⟩ := pole_inverse cmp
    have e := eq_inv_of_mul_eq_one_left one
    unfold η at e
    rw [inv_div,div_inv_eq_mul,inv_pow,mul_comm,←div_eq_mul_inv] at e
    exact ⟨z,e,sm⟩

end QSR.Integration.Ord.AxisField.Lower
