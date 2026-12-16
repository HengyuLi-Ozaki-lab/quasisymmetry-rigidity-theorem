import StepExtend
import StepSide
import StepTU
import StepLast

/-! Exact forward computation of a degree of a solution, including its
arclength derivative and magnetic quotient. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged
open private conv_match from Division

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B X W G : ℝ → Jets}

theorem recover_top (a : Trial k p w F V B) (s : ℝ) (j : ℕ) (hj : j ≤ k+2) :
    top k p w F V B s j = F s (k+2) j := by
  have t := recover_t a
  have u := recover_u a
  refine Prod.ext (t s j hj) (Prod.ext (u s j hj) ?_)
  cases j with
  | zero => exact recover_last a u (recover_tail a t u) s
  | succ i => exact recover_side a u s i (by omega)

def Agrees (k : ℕ) (D : Jets3) (F V B : ℝ → Jets) : Prop :=
  ∀ s n, n ≤ k+2 → ∀ j,
    D.pos s n j = F s n j ∧ D.vel s n j = V s n j ∧ D.mag s n j = B s n j

theorem recover (a : Trial k p w F V B) : Agrees k (extend k p w F V B) F V B := by
  let T := top k p w F V B
  have t (s : ℝ) (j : ℕ) (hj : j ≤ k+2) : T s j = F s (k+2) j := recover_top a s j hj
  intro s n hn j
  let H := lift k (F s) (T s)
  let R := speed k p V T s
  have hf (i : ℕ) (hi : i ≤ k+2) (b : ℕ) : H i b = F s i b := by
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact lift_lo _ _ lt b
    by_cases h : b ≤ k+2
    · exact (lift_hi _ _ h).trans (t s b h)
    · simp [H,lift,h,(a.test s).outF _ le_rfl b (by omega)]
  have hv (i : ℕ) (hi : i ≤ k+2) (b : ℕ) : R i b = V s i b := by
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact lift_lo _ _ lt b
    by_cases h : b ≤ k+2
    · have et : (fun z => T z b) = (fun z => F z (k+2) b) := funext fun z => t z b h
      unfold R speed
      rw [lift_hi _ _ h,a.vel _ _ (by omega) le_rfl b]
      simp only [et,t s b h]
    · simp [R,speed,lift,h,(a.test s).outV _ le_rfl b (by omega)]
  exact ⟨hf n hn j,hv n hn j,divide_exact a s H R hf hv n hn j⟩

theorem recover_from_low (a : Trial k p w F V B)
    (low : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j ∧ V s n j = W s n j ∧ B s n j = G s n j) :
    Agrees k (extend k p w X W G) F V B := by
  have e := extend_ext (k:=k) p w (fun s n h j => (low s n h j).1)
    (fun s n h j => (low s n h j).2.1) (fun s n h j => (low s n h j).2.2)
  rw [← e]
  exact recover a

theorem curl_agrees {D : Jets3} (a : Agrees k D F V B) (s : ℝ) (p : AtPoint) (j : ℕ) :
    curl k p (D.pos s) (D.mag s) j = curl k p (F s) (B s) j := by
  have f (n : ℕ) (h : n ≤ k+1) (i : ℕ) : D.pos s (n+1) i = F s (n+1) i :=
    (a s _ (by omega) i).1
  have g (n : ℕ) (h : n ≤ k+1) (i : ℕ) : D.mag s (n+1) i = B s (n+1) i :=
    (a s _ (by omega) i).2.2
  unfold curl
  congr 1 <;> apply conv_match <;> intro n h i <;> simp only [dX,dY,f n h,g n h]

end QSR.Integration.Ord.Lead.Perm.Body.Step
