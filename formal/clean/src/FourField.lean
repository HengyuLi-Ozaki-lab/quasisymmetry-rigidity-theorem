import FourInputs

/-! Normalize the magnetic quotient through degree four. Use the cubic
field for all lower degrees. At degree four the mass has constant
coefficient one, so the correction is exactly the endpoint difference. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged

def magnetic (p : AtPoint) (z : High) (F V : Jets) : Jets :=
  let q := small p.c p.M p.t z
  let w := prescribed p.c p.M p.t z
  Step.divide 2 p (Step.chart w 0) (mag p q V (p.spin F)) F V

theorem magnetic_ok (p : AtPoint) (z : High) (F V : Jets) (eV : V 0 0 = eT)
    (oV : ∀ n j, n < j → V n j = 0) (_oF : ∀ n j, n < j → F n j = 0)
    (f0 : ∀ j, F 0 j = 0) :
    (∀ n, n ≤ 4 → ∀ j, n < j → magnetic p z F V n j = 0) ∧
    (∀ n, n ≤ 4 → ∀ j, j ≤ n →
      conv scale (Step.chart (prescribed p.c p.M p.t z) 0).mass (magnetic p z F V) n j =
        Step.num p (Step.chart (prescribed p.c p.M p.t z) 0) F V n j) := by
  let q := small p.c p.M p.t z
  let w := prescribed p.c p.M p.t z
  let D := Step.chart w 0
  let A := mag p q V (p.spin F)
  let H := magnetic p z F V
  have info : Data3 p q w := by constructor <;> rfl
  have lo (n : ℕ) (hn : n < 4) (i : ℕ) : H n i = A n i :=
    Step.lift_lo (k:=2) A (fun j =>
      Step.num p D F V (2+2) j - conv scale D.mass (Step.clip 2 A) (2+2) j) hn i
  have out (n : ℕ) (hn : n ≤ 4) (i : ℕ) (hi : n < i) : H n i = 0 := by
    rcases lt_or_eq_of_le hn with h|rfl
    · exact (lo _ h i).trans (mag_out _ _ _ _ _ _ hi)
    · change Step.divide 2 p D A F V 4 i = 0
      simp [Step.divide,Step.lift,show ¬ i ≤ 4 by omega]
  have low : Below H A 4 :=
    ⟨lo,fun i hi => out 0 (by decide) i (Nat.pos_of_ne_zero hi)⟩
  have m := Step.mixed_mass_below (w:=D) 4
  refine ⟨out,?_⟩
  intro n hn j hj
  change conv scale D.mass H n j = Step.num p D F V n j
  rcases lt_or_eq_of_le hn with h|rfl
  · rw [(conv_lower scale (by simp [scale]) (by simp [scale]) m low).same n h j]
    have j0 : p.spin F 0 0 = 0 := by simp [AtPoint.spin,f0,scale]
    exact mag_ok p q w 0 info V (p.spin F) eV oV j0 n (by omega) j hj
  · have clipped : Below H (Step.clip 2 A) 4 :=
      ⟨fun n h i => (lo n h i).trans (Step.clip_lo (k:=2) A h i).symm,low.axis⟩
    have d := conv_split scale (by simp [scale]) (by simp [scale]) (by decide) m clipped j
    have z4 : Step.clip 2 A 4 j = 0 := by simp [Step.clip]
    have one (a : Triple) : scale 1 a = a := by simp [scale]
    have top : H 4 j = Step.num p D F V 4 j - conv scale D.mass (Step.clip 2 A) 4 j :=
      Step.lift_hi (k:=2) A (fun i =>
        Step.num p D F V (2+2) i - conv scale D.mass (Step.clip 2 A) (2+2) i) hj
    simp only [sub_self,zero_add,D.mass_one,one,z4,sub_zero,top] at d
    exact sub_left_inj.mp d

end QSR.Integration.Ord.Lead.Perm.Body.Four
