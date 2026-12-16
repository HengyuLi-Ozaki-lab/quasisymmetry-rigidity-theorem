import RowsW4b
import CheckCHDW4b
import CheckQW4b
import CheckRW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s : K} {γ : ResidueField O}

theorem fit0W4b (co : ConstantsIn O) (c : Base139 O σ)
    {aa : ResidueField O} (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (b : BoundW4a O σ (monW4a.eval σ)) (o : RowsW4b O σ (monW4a.eval σ))
    (rg : Reduces O (force140 σ) γ) (m : FirstW4a O σ γ) :
    Tiny134 O (monW4a.eval σ) (modelC0W4b.eval σ) ∧
    Tiny134 O (monW4a.eval σ) (modelH0W4b.eval σ) ∧
    Tiny134 O (monW4a.eval σ) (modelD0W4b.eval σ) ∧
    Tiny134 O (σ 9*σ 9) (modelQ0W4b.eval σ) ∧
    Tiny134 O (σ 9*σ 9) (modelR0W4b.eval σ) := by
  have neg {a : K} (e : Reduces O (a/σ 9) γ) : Tiny134 O (σ 9) (1*a+σ 9*(-1*force140 σ)) := by
    unfold Tiny134
    rw [one_mul,neg_one_mul,mul_neg,← sub_eq_add_neg,sub_div,mul_div_cancel_left₀ _ c.ng]
    simpa only [sub_self] using e.sub rg
  have sx : Tiny134 O (σ 9) (shiftX0W4a.eval σ) := by
    change Tiny134 O (σ 9) (((1:ℤ):K)*coreX140.eval σ+σ 9*(((-1:ℤ):K)*forceW4a.eval σ))
    rw [Int.cast_neg,Int.cast_one,forceW4a_eval]
    exact neg m.1
  have sv : Tiny134 O (σ 9) (shiftV0W4a.eval σ) := by
    change Reduces O ((((1:ℤ):K)*coreV140.eval σ+σ 9*forceW4a.eval σ)/σ 9) 0
    rw [Int.cast_one,one_mul,forceW4a_eval,add_div,mul_div_cancel_left₀ _ c.ng]
    simpa only [neg_add_cancel] using m.2.1.add rg
  have sb : Tiny134 O (σ 9) (shiftB0W4a.eval σ) := by
    change Tiny134 O (σ 9) (((1:ℤ):K)*coreB140.eval σ+σ 9*(((-1:ℤ):K)*forceW4a.eval σ))
    rw [Int.cast_neg,Int.cast_one,forceW4a_eval]
    exact neg m.2.2.1
  obtain ⟨eC,eH,eD,eQ,eR⟩ := o
  have cut {f : Form65}
      (e : Tiny134 O (monW4a.eval σ) ((Form65.mul jScaleW4a f).eval σ)) :
      Tiny134 O (σ 9*σ 9) (f.eval σ) := by
    rw [monW4a_eval,pow_two,mul_comm _ (σ 13)] at e
    exact extractW4a co c ra na e
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply eC.right140
    apply cmpW4a c b checkedC0W4b
    unfold remainC0W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply eH.right140
    apply cmpW4a c b checkedH0W4b
    unfold remainH0W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply eD.right140
    apply cmpW4a c b checkedD0W4b
    unfold remainD0W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply cut
    apply eQ.right140
    apply cmpW4a c b checkedQ0W4b
    unfold remainQ0W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply cut
    apply eR.right140
    apply cmpW4a c b checkedR0W4b
    unfold remainR0W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

theorem fit1W4b (co : ConstantsIn O) (c : Base139 O σ)
    {aa : ResidueField O} (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (b : BoundW4a O σ (monW4a.eval σ)) (o : RowsW4b O σ (monW4a.eval σ))
    (rg : Reduces O (force140 σ) γ) (m : SecondW4a O σ γ) :
    Tiny134 O (monW4a.eval σ) (modelC1W4b.eval σ) ∧
    Tiny134 O (monW4a.eval σ) (modelH1W4b.eval σ) ∧
    Tiny134 O (monW4a.eval σ) (modelD1W4b.eval σ) ∧
    Tiny134 O (σ 9*σ 9) (modelQ1W4b.eval σ) ∧
    Tiny134 O (σ 9*σ 9) (modelR1W4b.eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sx : Tiny134 O (σ 9) (shiftX1W4a.eval σ) := by
    simp only [shiftX1W4a,Form65.eval,Int.cast_one,Int.cast_zero,one_mul,mul_zero,add_zero]
    exact m.1
  have sv : Tiny134 O (σ 9) (shiftV1W4a.eval σ) := by
    simp only [shiftV1W4a,Form65.eval,Int.cast_one,Int.cast_zero,one_mul,mul_zero,add_zero]
    exact m.2.1
  have sb : Tiny134 O (σ 9) (shiftB1W4a.eval σ) := by
    change Reduces O ((((2:ℤ):K)*coreB140.eval σ+σ 9*forceW4a.eval σ)/σ 9) 0
    rw [forceW4a_eval,add_div,mul_div_assoc,mul_div_cancel_left₀ _ c.ng]
    convert ((coef136 co 2).mul m.2.2.1).add rg using 1
    push_cast
    ring
  obtain ⟨eC,eH,eD,eQ,eR⟩ := o
  have cut {f : Form65}
      (e : Tiny134 O (monW4a.eval σ) ((Form65.mul jScaleW4a f).eval σ)) :
      Tiny134 O (σ 9*σ 9) (f.eval σ) := by
    rw [monW4a_eval,pow_two,mul_comm _ (σ 13)] at e
    exact extractW4a co c ra na e
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply eC.right140
    apply cmpW4a c b checkedC1W4b
    unfold remainC1W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply eH.right140
    apply cmpW4a c b checkedH1W4b
    unfold remainH1W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply eD.right140
    apply cmpW4a c b checkedD1W4b
    unfold remainD1W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply cut
    apply eQ.right140
    apply cmpW4a c b checkedQ1W4b
    unfold remainQ1W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _
  · apply cut
    apply eR.right140
    apply cmpW4a c b checkedR1W4b
    unfold remainR1W4b
    apply remainBoundW4a c b sx sv sb
    all_goals exact pert_bound140 c b.toBound140 _ _ _ _ _

end QSR.Integration.Ord.AxisField.Lower
