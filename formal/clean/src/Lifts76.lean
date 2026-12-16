import Limit75
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

noncomputable def V76 := (k h)^2 * S74 h
noncomputable def F76 (C : ℂ) := V76 h - algebraMap ℂ K C * X h

theorem xrates76 (co : ConstantsIn O) {b v : ResidueField O} (g : Tangent69 h O η)
    (fix : FrozenRate75 h O co η b v) :
    Reduces O (η*X h) 1 ∧ Reduces O (η^2*δ (X h)) 2 ∧
    Reduces O (η^3*δ (δ (X h))) 8 ∧ Reduces O (η^4*δ (δ (δ (X h)))) 48 := by
  obtain ⟨_,p,all,d,_⟩ := fix
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have md := intrinsic_stable h _ mx
  have hx : Reduces O (η*X h) 1 := by rw [p]; exact Reduces.one O
  have hd : Reduces O (η^2*δ (X h)) 2 := by
    simpa only [Nat.cast_one,mul_one] using rate75 h g all d mx 1 (by simpa only [pow_one] using hx :
      Reduces O (η^1*X h) 1)
  have hf : Reduces O (η^3*δ (δ (X h))) 8 := by
    have a := rate75 h g all d md 2 hd
    norm_num at a
    exact a
  refine ⟨hx,hd,hf,?_⟩
  have a := rate75 h g all d (intrinsic_stable h _ md) 3 hf
  norm_num at a
  exact a

/-- Choose a complex square root with the sign of the actual residue. -/
theorem lifts76 (co : ConstantsIn O) {b v w : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hb : Reduces O (η / (k h)⁻¹^2) b) (g : Tangent69 h O η)
    (fix : FrozenRate75 h O co η b v) :
    ∃ C : ℂ, C^2 = -4*(m.a:ℂ)^2 ∧ putConstant co C = -2*b*v ∧
      F76 h C ∈ intrinsic h ∧ Reduces O (η*F76 h C) 0 := by
  have q : b^2*v^2 + (putConstant co (m.a:ℂ))^2 = 0 := fix.2.2.2.2.1
  have lift : ∃ C : ℂ, C^2 = -4*(m.a:ℂ)^2 ∧ putConstant co C = -2*b*v := by
    obtain ⟨C,hC⟩ := IsAlgClosed.exists_pow_nat_eq (-4*(m.a:ℂ)^2) (n:=2) (by decide)
    have eq : (putConstant co C)^2 = (-2*b*v)^2 := by
      rw [← map_pow,hC,map_mul,map_neg,map_ofNat,map_pow]
      linear_combination -4*q
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨C,hC,e⟩
    · exact ⟨-C,by rw [neg_sq,hC],by rw [map_neg,e,neg_neg]⟩
  obtain ⟨C,hC,red⟩ := lift
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mv : V76 h ∈ intrinsic h := mul_mem (pow_mem (l (first_coords h).1) 2) (mem74 h).1
  refine ⟨C,hC,red,sub_mem mv (mul_mem ((intrinsic h).algebraMap_mem C) mx),?_⟩
  obtain ⟨hx,hd,_⟩ := xrates76 h co g fix
  obtain ⟨my,_,me,_⟩ := xy70 h g
  have hs : Reduces O (S74 h) (-2*v) :=
    (w70 h co st g hw hu hx (Reduces.self (⟨_,my⟩ : O)) hd (Reduces.self (⟨_,me⟩ : O))).1
  rw [inv_pow,div_inv_eq_mul] at hb
  have rc := co.specialize C
  rw [red] at rc
  unfold F76 V76
  convert (hb.mul hs).sub (rc.mul hx) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

