import BodyMag
import BodyTrialPos

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

theorem curl_mag (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (a : Data3 p q w) (j : ℕ) :
    let X := trialF p.c p.M p.t q (p.x^2) p.y
    let D := trialD p.c p.M p.t q (p.x^2) p.y
    curl3 p w l X D j =
      curl p X (mag p q (flow3 p X D) (p.spin X)) j - curlTarget w 2 j := by
  intro X D
  let V := flow3 p X D
  have oX (n i : ℕ) (h : n < i) : X n i = 0 := trial_outF _ _ _ _ _ _ n i h
  have oD (n i : ℕ) (h : n < i) : D n i = 0 := trial_outD _ _ _ _ _ _ n i h
  have oV (n i : ℕ) (h : n < i) : V n i = 0 := by
    have z : i ≠ 0 := by omega
    simp [V,flow3,z,oX n i h,oD n i h,AtPoint.conn]
  have e (n i : ℕ) (h : n ≤ 2) :
      field3 w (num p w l X (flow3 p X D)) (n+1) i =
        mag p q (flow3 p X D) (p.spin X) (n+1) i :=
    mag_eq p q w l a X V rfl oV oX (n+1) (by omega) i
  unfold curl3 curl conv
  congr 1
  congr 1 <;> refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i _ => ?_
  all_goals
    have hl : n ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simp only [dX,dY,e n _ hl]

end QSR.Integration.Ord.Lead.Perm.Body
