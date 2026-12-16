import IntegralW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]

noncomputable def chosenW2e (u : MonW2e) (xs : ZRowW2e) : Prop :=
  (weightedW2e u = 9 ∧ xs=formal0W2e) ∨ (weightedW2e u = 9 ∧ xs=formal1W2e) ∨
  (weightedW2e u = 8 ∧ xs=formal2W2e) ∨ (weightedW2e u = 7 ∧ xs=formal3W2e)

noncomputable def holeW2e (x : MonW2e) : Prop :=
  x = (13,0,0,0) ∨ x = (12,0,1,0) ∨ x = (0,13,0,0) ∨ x = (0,12,1,0)

noncomputable def collectW2e (u x : MonW2e) : ZRowW2e → Polynomial ℤ
  := @List.rec _ (fun _ => Polynomial ℤ) 0
    (fun z _ r => (if x = u+z.2 then z.1 else 0)+r)

theorem cNilW2e (u x : MonW2e) : collectW2e u x [] = 0 := rfl
theorem cConsW2e (u x : MonW2e) (a : Polynomial ℤ) (y : MonW2e) (ys : ZRowW2e) :
    collectW2e u x ((a,y)::ys) = (if x = u+y then a else 0) + collectW2e u x ys := rfl

variable {n : ℕ}

noncomputable def supportW2e (col : Fin n → MonW2e) (u : MonW2e) (xs : ZRowW2e) : Prop :=
  ∀ z ∈ xs, holeW2e (u+z.2) ∨ ∃ j, col j = u+z.2

noncomputable def testW2e (col shift : Fin n → MonW2e) (rows : Fin n → ZRowW2e) : Prop :=
  Function.Injective col ∧ (∃ i, col i = (12,1,0,0)) ∧
    ∀ i, chosenW2e (shift i) (rows i) ∧ supportW2e col (shift i) (rows i)

noncomputable def squareW2e (col shift : Fin n → MonW2e) (rows : Fin n → ZRowW2e) :
    Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  Matrix.of fun i j => collectW2e (shift i) (col j) (rows i)

theorem rowW2e (φ : Polynomial ℤ →+* F) {v : MonW2e → F}
    (h : kernelW2e (φ Polynomial.X) v)
    {u : MonW2e} {xs : ZRowW2e} (fit : chosenW2e u xs) :
    formW2e u v (specW2e φ xs) = 0 := by
  rcases fit with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · rw [spec0W2e]
    exact h.1 _ e
  · rw [spec1W2e]
    exact h.2.1 _ e
  · rw [spec2W2e]
    exact h.2.2.1 _ e
  · rw [spec3W2e]
    exact h.2.2.2 _ e

theorem sumW2e (φ : Polynomial ℤ →+* F) (v : MonW2e → F)
    (zero : ∀ x, holeW2e x → v x=0)
    (col : Fin n → MonW2e) (inj : Function.Injective col)
    (u : MonW2e) (xs : ZRowW2e) (cov : supportW2e col u xs) :
    (∑ j, φ (collectW2e u (col j) xs)*v (col j)) =
      formW2e u v (specW2e φ xs) := by
  induction xs with
  | nil => simp [cNilW2e,specW2e,fNilW2e]
  | cons z zs ih =>
    obtain ⟨a,x⟩ := z
    have head : holeW2e (u+x) ∨ ∃ j, col j = u+x :=
      cov (a,x) (by simp)
    have tail : supportW2e col u zs :=
      fun z hz => cov z (List.mem_cons_of_mem _ hz)
    have sep : specW2e φ ((a,x)::zs) = (φ a,x)::specW2e φ zs := rfl
    simp only [cConsW2e,map_add,add_mul,Finset.sum_add_distrib,sep,fConsW2e,ih tail]
    congr 1
    rcases head with del | ⟨j,hj⟩
    · rw [zero _ del,mul_zero]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : col i = u+x
      · rw [h,zero _ del,mul_zero]
      · rw [if_neg h,map_zero,zero_mul]
    · rw [Finset.sum_eq_single j]
      · rw [if_pos hj,hj]
      · intro i _ ne
        rw [if_neg (fun h => ne (inj (h.trans hj.symm))),map_zero,zero_mul]
      · simp

end QSR.Integration.Ord.AxisField.Lower

