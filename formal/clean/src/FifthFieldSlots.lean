import FifthFieldLow

/-! Scalar slots of the triangular magnetic recurrence on the standard
chart. Only supported lower slots are referenced. Rewriting a single row
does not expand the position, velocity or numerator. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged

private theorem act_zero (t : Triple) : scale 0 t = 0 := by simp [scale]
private theorem act_vanish (a : ℝ) : scale a 0 = 0 := by simp [scale]

private theorem slot {w : Step.Data} (p : AtPoint) (F V : Jets) {n i : ℕ}
    {R : Jets → Triple} (hn : n ≤ 5) (hi : i ≤ n)
    (e : ∀ B : Jets, (∀ a, a ≤ 5 → ∀ b, a < b → B a b = 0) → cost w B n i = R B) :
    magnetic p w F V n i = Step.num p w F V n i - R (magnetic p w F V) := by
  rw [magnetic_slot p w F V n hn i hi,e _ (magnetic_ok p w F V).1]

variable (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (g : ℕ → ℝ)
  (a : ℝ) (d : ℕ → ℝ) (F V : Jets)

theorem magnetic_0_0 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 0 0 = Step.num p W F V 0 0 - (0) := by
  intro W B
  apply slot (R:=fun B => 0) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_1_0 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 1 0 = Step.num p W F V 1 0 - (scale (-1) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_1_1 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 1 1 = Step.num p W F V 1 1 - (0) := by
  intro W B
  apply slot (R:=fun B => 0) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_2_0 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 2 0 = Step.num p W F V 2 0 - (scale (-1) (B 1 0) +
      scale (w.m₂ 0) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 1 0) +
      scale (w.m₂ 0) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_2_1 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 2 1 = Step.num p W F V 2 1 - (scale (-1) (B 1 1) +
      scale (w.m₂ 1) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 1 1) +
      scale (w.m₂ 1) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_2_2 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 2 2 = Step.num p W F V 2 2 - (scale (w.m₂ 2) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (w.m₂ 2) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_3_0 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 3 0 = Step.num p W F V 3 0 - (scale (-1) (B 2 0) +
      scale (w.m₂ 0) (B 1 0) +
      scale (w.m₃ 0) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 2 0) +
      scale (w.m₂ 0) (B 1 0) +
      scale (w.m₃ 0) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_3_1 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 3 1 = Step.num p W F V 3 1 - (scale (-1) (B 2 1) +
      scale (w.m₂ 0) (B 1 1) +
      scale (w.m₂ 1) (B 1 0) +
      scale (w.m₃ 1) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 2 1) +
      scale (w.m₂ 0) (B 1 1) +
      scale (w.m₂ 1) (B 1 0) +
      scale (w.m₃ 1) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_3_2 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 3 2 = Step.num p W F V 3 2 - (scale (-1) (B 2 2) +
      scale (w.m₂ 1) (B 1 1) +
      scale (w.m₂ 2) (B 1 0) +
      scale (w.m₃ 2) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 2 2) +
      scale (w.m₂ 1) (B 1 1) +
      scale (w.m₂ 2) (B 1 0) +
      scale (w.m₃ 2) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_3_3 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 3 3 = Step.num p W F V 3 3 - (scale (w.m₂ 2) (B 1 1) +
      scale (w.m₃ 3) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (w.m₂ 2) (B 1 1) +
      scale (w.m₃ 3) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_4_0 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 4 0 = Step.num p W F V 4 0 - (scale (-1) (B 3 0) +
      scale (w.m₂ 0) (B 2 0) +
      scale (w.m₃ 0) (B 1 0) +
      scale (l 0) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 3 0) +
      scale (w.m₂ 0) (B 2 0) +
      scale (w.m₃ 0) (B 1 0) +
      scale (l 0) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_4_1 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 4 1 = Step.num p W F V 4 1 - (scale (-1) (B 3 1) +
      scale (w.m₂ 0) (B 2 1) +
      scale (w.m₂ 1) (B 2 0) +
      scale (w.m₃ 0) (B 1 1) +
      scale (w.m₃ 1) (B 1 0) +
      scale (l 1) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 3 1) +
      scale (w.m₂ 0) (B 2 1) +
      scale (w.m₂ 1) (B 2 0) +
      scale (w.m₃ 0) (B 1 1) +
      scale (w.m₃ 1) (B 1 0) +
      scale (l 1) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_4_2 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 4 2 = Step.num p W F V 4 2 - (scale (-1) (B 3 2) +
      scale (w.m₂ 0) (B 2 2) +
      scale (w.m₂ 1) (B 2 1) +
      scale (w.m₂ 2) (B 2 0) +
      scale (w.m₃ 1) (B 1 1) +
      scale (w.m₃ 2) (B 1 0) +
      scale (l 2) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 3 2) +
      scale (w.m₂ 0) (B 2 2) +
      scale (w.m₂ 1) (B 2 1) +
      scale (w.m₂ 2) (B 2 0) +
      scale (w.m₃ 1) (B 1 1) +
      scale (w.m₃ 2) (B 1 0) +
      scale (l 2) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_4_3 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 4 3 = Step.num p W F V 4 3 - (scale (-1) (B 3 3) +
      scale (w.m₂ 1) (B 2 2) +
      scale (w.m₂ 2) (B 2 1) +
      scale (w.m₃ 2) (B 1 1) +
      scale (w.m₃ 3) (B 1 0) +
      scale (l 3) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 3 3) +
      scale (w.m₂ 1) (B 2 2) +
      scale (w.m₂ 2) (B 2 1) +
      scale (w.m₃ 2) (B 1 1) +
      scale (w.m₃ 3) (B 1 0) +
      scale (l 3) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_4_4 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 4 4 = Step.num p W F V 4 4 - (scale (w.m₂ 2) (B 2 2) +
      scale (w.m₃ 3) (B 1 1) +
      scale (l 4) (B 0 0)) := by
  intro W B
  apply slot (R:=fun B => scale (w.m₂ 2) (B 2 2) +
      scale (w.m₃ 3) (B 1 1) +
      scale (l 4) (B 0 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_5_0 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 5 0 = Step.num p W F V 5 0 - (scale (-1) (B 4 0) +
      scale (w.m₂ 0) (B 3 0) +
      scale (w.m₃ 0) (B 2 0) +
      scale (l 0) (B 1 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 4 0) +
      scale (w.m₂ 0) (B 3 0) +
      scale (w.m₃ 0) (B 2 0) +
      scale (l 0) (B 1 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_5_1 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 5 1 = Step.num p W F V 5 1 - (scale (-1) (B 4 1) +
      scale (w.m₂ 0) (B 3 1) +
      scale (w.m₂ 1) (B 3 0) +
      scale (w.m₃ 0) (B 2 1) +
      scale (w.m₃ 1) (B 2 0) +
      scale (l 0) (B 1 1) +
      scale (l 1) (B 1 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 4 1) +
      scale (w.m₂ 0) (B 3 1) +
      scale (w.m₂ 1) (B 3 0) +
      scale (w.m₃ 0) (B 2 1) +
      scale (w.m₃ 1) (B 2 0) +
      scale (l 0) (B 1 1) +
      scale (l 1) (B 1 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]

theorem magnetic_5_2 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 5 2 = Step.num p W F V 5 2 - (scale (-1) (B 4 2) +
      scale (w.m₂ 0) (B 3 2) +
      scale (w.m₂ 1) (B 3 1) +
      scale (w.m₂ 2) (B 3 0) +
      scale (w.m₃ 0) (B 2 2) +
      scale (w.m₃ 1) (B 2 1) +
      scale (w.m₃ 2) (B 2 0) +
      scale (l 1) (B 1 1) +
      scale (l 2) (B 1 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 4 2) +
      scale (w.m₂ 0) (B 3 2) +
      scale (w.m₂ 1) (B 3 1) +
      scale (w.m₂ 2) (B 3 0) +
      scale (w.m₃ 0) (B 2 2) +
      scale (w.m₃ 1) (B 2 1) +
      scale (w.m₃ 2) (B 2 0) +
      scale (l 1) (B 1 1) +
      scale (l 2) (B 1 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_5_3 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 5 3 = Step.num p W F V 5 3 - (scale (-1) (B 4 3) +
      scale (w.m₂ 0) (B 3 3) +
      scale (w.m₂ 1) (B 3 2) +
      scale (w.m₂ 2) (B 3 1) +
      scale (w.m₃ 1) (B 2 2) +
      scale (w.m₃ 2) (B 2 1) +
      scale (w.m₃ 3) (B 2 0) +
      scale (l 2) (B 1 1) +
      scale (l 3) (B 1 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 4 3) +
      scale (w.m₂ 0) (B 3 3) +
      scale (w.m₂ 1) (B 3 2) +
      scale (w.m₂ 2) (B 3 1) +
      scale (w.m₃ 1) (B 2 2) +
      scale (w.m₃ 2) (B 2 1) +
      scale (w.m₃ 3) (B 2 0) +
      scale (l 2) (B 1 1) +
      scale (l 3) (B 1 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_5_4 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 5 4 = Step.num p W F V 5 4 - (scale (-1) (B 4 4) +
      scale (w.m₂ 1) (B 3 3) +
      scale (w.m₂ 2) (B 3 2) +
      scale (w.m₃ 2) (B 2 2) +
      scale (w.m₃ 3) (B 2 1) +
      scale (l 3) (B 1 1) +
      scale (l 4) (B 1 0)) := by
  intro W B
  apply slot (R:=fun B => scale (-1) (B 4 4) +
      scale (w.m₂ 1) (B 3 3) +
      scale (w.m₂ 2) (B 3 2) +
      scale (w.m₃ 2) (B 2 2) +
      scale (w.m₃ 3) (B 2 1) +
      scale (l 3) (B 1 1) +
      scale (l 4) (B 1 0)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

theorem magnetic_5_5 :
    let W := Step.chart5 w l g a d
    let B := magnetic p W F V
    B 5 5 = Step.num p W F V 5 5 - (scale (w.m₂ 2) (B 3 3) +
      scale (w.m₃ 3) (B 2 2) +
      scale (l 4) (B 1 1)) := by
  intro W B
  apply slot (R:=fun B => scale (w.m₂ 2) (B 3 3) +
      scale (w.m₃ 3) (B 2 2) +
      scale (l 4) (B 1 1)) p F V (by decide) (by decide)
  intro X hx
  norm_num [cost,W,Finset.sum_range_succ,Step.chart5,mass,density,term,form,
    act_zero,act_vanish,hx,add_assoc]
  rfl

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
