import BodyCandidate

/-! The untruncated convolution computes an exact magnetic quotient through
degree three. The numerator can initially be any rectangular series.
Triangular support is proved separately for a candidate from position and
velocity coefficients. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged
open private action_cancel conv_match from Division

def field3 (w : Params ℝ ℝ) (N : Jets) : Jets := conv scale (invM w) N

theorem field3_eq (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (N : Jets)
    (n : ℕ) (hn : n ≤ 3) (j : ℕ) :
    conv scale (mass w l) (field3 w N) n j = N n j := by
  apply action_cancel
  intro a ha b
  rw [← invM_through_three w (ha.trans hn)]
  exact conv_match _ (fun i hi => mass_low w l (by decide : 4 ≤ 4) i (by omega))
    (fun _ _ _ => rfl) b

private theorem out_conv {A C : Type*} [Zero A] [AddCommMonoid C]
    (f : ℝ → A → C) (x : ∀ z, f 0 z = 0) (y : ∀ z, f z 0 = 0)
    {P : Form} {Q : Series A}
    (a : ∀ n, n ≤ 3 → ∀ j, n < j → P n j = 0)
    (b : ∀ n, n ≤ 3 → ∀ j, n < j → Q n j = 0)
    (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : n < j) :
    conv f P Q n j = 0 := by
  apply Finset.sum_eq_zero
  intro h hh
  have ih := Finset.mem_range.mp hh
  apply Finset.sum_eq_zero
  intro i _
  by_cases k : h < i
  · rw [a h (by omega) i k,x]
  · rw [b (n-h) (by omega) (j-i) (by omega),y]

private theorem out_form {n j : ℕ} (hj : n < j) (d : ℕ) (v : Fin (d+1) → ℝ) :
    form d v n j = 0 := by
  unfold form
  split_ifs <;> first | rfl | omega

private theorem out_delta {n j : ℕ} (hj : n < j) (w : Params ℝ ℝ) :
    (term 0 0 1 - density w : Form) n j = 0 := by
  simp [density,out_form hj,term,show j ≠ 0 by omega]

private theorem out_inv (w : Params ℝ ℝ) (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : n < j) :
    invM w n j = 0 := by
  let P : Form := term 0 0 1 - density w
  have a : ∀ n, n ≤ 3 → ∀ j, n < j → P n j = 0 := fun _ _ _ e => out_delta e w
  have b := out_conv (· * ·) zero_mul mul_zero a a
  have d := out_conv (· * ·) zero_mul mul_zero b a
  change (term 0 0 1 + P + conv (· * ·) P P +
    conv (· * ·) (conv (· * ·) P P) P : Form) n j = 0
  simp [a n hn j hj,b n hn j hj,d n hn j hj,term,show j ≠ 0 by omega]

private theorem out_flux (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (n : ℕ) (_hn : n ≤ 3) (j : ℕ) (hj : n < j) : fluxI w l n j = 0 := by
  have z : ¬(n = 2 ∧ j = 2) := by omega
  simp [fluxI,current,density,out_form hj,QSR.Projection.Gauged.ψ,term,z,show j ≠ 0 by omega]

theorem field3_support (w : Params ℝ ℝ) (N : Jets)
    (outN : ∀ n, n ≤ 3 → ∀ j, n < j → N n j = 0)
    (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : n < j) : field3 w N n j = 0 :=
  out_conv scale (by simp [scale]) (by simp [scale]) (out_inv w) outN n hn j hj

theorem num_support (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F V : Jets)
    (outF : ∀ n, n ≤ 3 → ∀ j, n < j → F n j = 0)
    (outV : ∀ n, n ≤ 3 → ∀ j, n < j → V n j = 0)
    (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : n < j) : num p w l F V n j = 0 := by
  have d := out_conv scale (by simp [scale]) (by simp [scale]) (out_flux w l) outV n hn j hj
  simp only [num,Pi.add_apply,d,zero_add,AtPoint.spin,
    outF n hn (j+1) (by omega),if_neg (show j ≠ 0 by omega)]
  by_cases e : j = n+1
  · subst j
    simp [scale]
  · simp [outF n hn (j-1) (by omega),scale]

theorem field3_num_support (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F V : Jets)
    (outF : ∀ n, n ≤ 3 → ∀ j, n < j → F n j = 0)
    (outV : ∀ n, n ≤ 3 → ∀ j, n < j → V n j = 0)
    (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : n < j) :
    field3 w (num p w l F V) n j = 0 :=
  field3_support w _ (num_support p w l F V outF outV) n hn j hj

end QSR.Integration.Ord.Lead.Perm.Body
