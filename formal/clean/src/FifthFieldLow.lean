import FifthField

/-! Reuse the degree-four quotient across the free fourth density and
fifth current. At degree five only one row of the numerator and the
strict lower magnetic jet are read. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor (Agree)

theorem magnetic_low {p : AtPoint} {w : Params ℝ ℝ} {F V X Y B : Jets} {l₀ : Fin 5 → ℝ}
    (a : Step.Test 2 p (Step.chart w l₀) X Y B)
    (fx : Agree 4 F X) (vy : Agree 4 V Y)
    (l : Fin 5 → ℝ) (g : ℕ → ℝ) (n3 : ℝ) (d : ℕ → ℝ) :
    Agree 4 (magnetic p (Step.chart5 w l g n3 d) F V) B := by
  have t := Step.density_change a l
  have hf : Agree 4 (Step.chart5 w l g n3 d).flux (Step.chart w l).flux := by
    intro n hn j
    simp [Step.chart5,Step.chart,show n ≠ 5 by omega]
  apply magnetic_unique _ _ _ _ _ (by decide) t.outB
  intro n hn j hj
  change conv scale (Step.chart w l).mass B n j = _
  rw [t.field n hn j hj]
  simp only [Step.num,Pi.add_apply,Agree.product scale hf vy n hn j,AtPoint.spin,fx n hn]

theorem magnetic_four (p : AtPoint) (z : High) {F V : Jets}
    (fx : Agree 4 F (locF p z)) (vy : Agree 4 V (locV p z))
    (l : Fin 5 → ℝ) (g : ℕ → ℝ) (n3 : ℝ) (d : ℕ → ℝ) :
    Agree 4 (magnetic p (Step.chart5 (prescribed p.c p.M p.t z) l g n3 d) F V)
      (Four.magnetic p z (locF p z) (locV p z)) :=
  magnetic_low (Four.point_test allRad allLon allVol allRot p z) fx vy l g n3 d

theorem magnetic_five (p : AtPoint) (z : High) {F V : Jets}
    (fx : Agree 4 F (locF p z)) (vy : Agree 4 V (locV p z))
    (l : Fin 5 → ℝ) (g : ℕ → ℝ) (n3 : ℝ) (d : ℕ → ℝ) (i : ℕ) (hi : i ≤ 5) :
    let w := Step.chart5 (prescribed p.c p.M p.t z) l g n3 d
    magnetic p w F V 5 i = Step.num p w F V 5 i -
      cost w (Four.magnetic p z (locF p z) (locV p z)) 5 i := by
  intro w
  have low := magnetic_four p z fx vy l g n3 d
  rw [magnetic_slot _ _ _ _ 5 le_rfl i hi]
  exact congrArg (Step.num p w F V 5 i - ·) (cost_congr w (fun n hn => low n (by omega)) i)

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
