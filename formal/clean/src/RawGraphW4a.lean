import GraphBoundW4a
import CheckW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K} {aa : ResidueField O}


variable {γ : ResidueField O}

theorem asJetZeroW4a (d : JetZeroW4a O σ) :
    Tiny134 O (σ 9 * σ 13) (jPW4a.eval σ) := by
  unfold JetZeroW4a at d
  convert d using 1
  simp only [jPW4a,jetPW4a,rhoW4a,adsW4a,Form65.eval]
  push_cast
  ring

theorem asJetOneW4a (d : JetOneW4a O σ) :
    Tiny134 O (σ 9 * σ 13) (jBothW4a.eval σ) := by
  obtain ⟨eX,eV⟩ := d
  convert eX.add (eV.num (-4)) using 1
  simp only [jBothW4a,jXW4a,jVW4a,jetXW4a,jetVW4a,adsWW4a,adsW4a,rhoW4a,
    forceW4a,force140,Form65.eval]
  push_cast
  ring

theorem rawZeroW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (b : BoundW4a O σ (monW4a.eval σ)) (o : ObservedW4a O σ (monW4a.eval σ))
    (rg : Reduces O (force140 σ) γ) (m : FirstW4a O σ γ) (jets : JetZeroW4a O σ)
    (j : SpanW4a O σ t) :
    Tiny134 O (σ 9*t) (targetX0W4a.eval σ) ∧
    Tiny134 O (σ 9*t) (targetV0W4a.eval σ) ∧
    Tiny134 O (σ 9*t) (targetB0W4a.eval σ) := by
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
  have b1 := goW4a c j b
  have ep := asJetZeroW4a jets
  refine ⟨?_,?_,?_⟩

  · apply extractW4a co c ra na
    apply (mixSpanW4a c j o (-1) 0 (-2) ep).right140
    apply cmpW4a c b1 checkX0W4a
    unfold jErrX0W4a
    apply gapSpanW4a co c j b.toBound140 sx sv sb
    all_goals exact pertSpanW4a c j b.toBound140 _ _ _ _ _ _

  · apply extractW4a co c ra na
    apply (mixSpanW4a c j o 1 1 2 ep).right140
    apply cmpW4a c b1 checkV0W4a
    unfold jErrV0W4a
    apply gapSpanW4a co c j b.toBound140 sx sv sb
    all_goals exact pertSpanW4a c j b.toBound140 _ _ _ _ _ _

  · apply extractW4a co c ra na
    apply (mixSpanW4a c j o (-1) (-1) (-3) ep).right140
    apply cmpW4a c b1 checkB0W4a
    unfold jErrB0W4a
    apply gapSpanW4a co c j b.toBound140 sx sv sb
    all_goals exact pertSpanW4a c j b.toBound140 _ _ _ _ _ _

theorem rawOneW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (b : BoundW4a O σ (monW4a.eval σ)) (o : ObservedW4a O σ (monW4a.eval σ))
    (rg : Reduces O (force140 σ) γ) (m : SecondW4a O σ γ) (jets : JetOneW4a O σ)
    (j : SpanW4a O σ t) :
    Tiny134 O (σ 9*t) (targetB1W4a.eval σ) := by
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
  have b1 := goW4a c j b
  have ep := asJetOneW4a jets

  · apply extractW4a co c ra na
    apply (mixSpanW4a c j o 2 0 1 ep).right140
    apply cmpW4a c b1 checkB1W4a
    unfold jErrB1W4a
    apply gapSpanW4a co c j b.toBound140 sx sv sb
    all_goals exact pertSpanW4a c j b.toBound140 _ _ _ _ _ _

end QSR.Integration.Ord.AxisField.Lower
