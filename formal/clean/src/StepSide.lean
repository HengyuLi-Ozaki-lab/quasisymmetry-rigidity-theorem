import StepCurl
import StepLift

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B : ℝ → Jets}

theorem recover_side (a : Trial k p w F V B)
    (hu : ∀ s j, j ≤ k+2 → first k p w F V s j = (F s (k+2) j).2.1)
    (s : ℝ) (j : ℕ) (hj : j ≤ k+1) :
    side k p w F V s j = (F s (k+2) (j+1)).2.2 := by
  let H := lift k (F s) (tu k p w F V s)
  have low (n : ℕ) (hn : n ≤ k+1) (i : ℕ) : F s n i = H n i :=
    (lift_lo _ _ (by omega) _).symm
  obtain ⟨hx,hy⟩ := mixed_columns low ((a.test s).outF 1 (by omega))
  have dx : Change (dX (F s)) (dX H) (k+1) j eU
      (dX (F s) (k+1) j - dX H (k+1) j) :=
    ⟨hx,by simp [dX,(a.test s).left,scale],rfl⟩
  have dy : Change (dY (F s)) (dY H) (k+1) j eV
      (dY (F s) (k+1) j - dY H (k+1) j) :=
    ⟨hy,by simp [dY,(a.test s).right,scale],rfl⟩
  have z : Change (V s) (clip k (V s)) (k+1) j eT 0 := by
    refine ⟨⟨fun n hn i => (clip_lo _ (by omega) _).symm,?_⟩,(a.test s).base,?_⟩
    · intro i hi
      exact (a.test s).outV _ (by omega) i (by omega)
    · rw [clip_lo _ (by omega),sub_self]
  have d := dot_split (by omega : 0 < k+1) z (cross_split (by omega) dx dy)
  rw [(a.test s).volumeEq j hj] at d
  have x : (H (k+2) j).2.1 = (F s (k+2) j).2.1 := by
    unfold H
    rw [lift_hi _ _ (by omega)]
    exact hu s j (by omega)
  have y : (H (k+2) (j+1)).2.2 = 0 := by
    unfold H
    rw [lift_hi _ _ (by omega)]
    rfl
  simp [dot,cross,eT,eU,eV,dX,dY,scale,x,y] at d
  apply (div_eq_iff (show (j:ℝ)+1 ≠ 0 by positivity)).mpr
  change w.vol (k+1) j - conv dot (clip k (V s)) (conv cross (dX H) (dY H)) (k+1) j = _
  rw [d]
  ring

theorem recover_tail (a : Trial k p w F V B)
    (ht : ∀ s j, j ≤ k+2 → tan k (p s) w (F s) (V s) j = (F s (k+2) j).1)
    (hu : ∀ s j, j ≤ k+2 → first k p w F V s j = (F s (k+2) j).2.1)
    (s : ℝ) (j : ℕ) (hj : 1 ≤ j) (hz : j ≤ k+2) :
    exceptZero k p w F V s j = F s (k+2) j := by
  refine Prod.ext (ht s j hz) (Prod.ext (hu s j hz) ?_)
  cases j with
  | zero => omega
  | succ i => exact recover_side a hu s i (by omega)

end QSR.Integration.Ord.Lead.Perm.Body.Step
