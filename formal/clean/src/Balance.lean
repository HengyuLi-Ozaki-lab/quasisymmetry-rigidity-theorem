import Columns

/-! One set of ordinary Taylor coefficients shared by all three layers.
The unknown quartic part of the density is retained in both I and M.
All equations compare original products before the triangular recursion. -/
noncomputable section
namespace QSR.Projection.Gauged
variable {K ι : Type*} [Field K] {d : ℕ}
  {c : Params K ι} {m : Fin 5 → K} {F B : ι → Series (Vec K)}

structure Balance (c : Params K ι) (m : Fin 5 → K) (F B : ι → Series (Vec K)) : Prop where
  support : ∀ s n, n ≤ 4 → ∀ j, n < j → B s n j = 0
  field : ∀ s n, n ≤ 4 → ∀ j, conv scale (mass c m) (B s) n j = totalNum c m F s n j
  radialEq : ∀ s n, 2 ≤ n → n ≤ 4 → ∀ j, j ≤ n →
    conv dot (totalNum c m F s) (radial (F s)) n j =
    conv (· * ·) (mass c m) (radialTarget c) n j
  pairEq : ∀ s n, 2 ≤ n → n ≤ 4 → ∀ j, j ≤ n →
    conv dot (totalNum c m F s) (arc c F s) n j =
    conv (· * ·) (mass c m) (strengthPair c) n j
  volumeEq : ∀ s n, 1 ≤ n → n ≤ 3 → ∀ j, j ≤ n →
    conv dot (arc c F s) (conv cross (dX (F s)) (dY (F s))) n j = mass c m n j
  curlEq : ∀ s n, 1 ≤ n → n ≤ 3 → ∀ j, j ≤ n →
    conv dot (dX (B s)) (dY (F s)) n j - conv dot (dY (B s)) (dX (F s)) n j =
      curlTarget c n j

def factorsAt (c : Params K ι) (m : Fin 5 → K) (F B : ι → Series (Vec K)) (d : ℕ) :
    Factors K ι := ⟨F,arc c F,totalNum c m F,B,form 4 m d⟩

theorem common_pair (hd : 2 ≤ d) (hu : d ≤ 4) (c : Params K ι) (m : Fin 5 → K)
    (T : Series K) (ht : ∀ j, j ≠ 0 → T 0 j = 0) (i : ℕ) :
    conv (· * ·) (mass c m) T d i = conv (· * ·) (density c) T d i + form 4 m d i * T 0 0 := by
  have hM : Below (mass c m) (density c) d :=
    ⟨mass_low c m hu,fun j h => by simp [mass,density,form,term,h]⟩
  have eq := conv_split (· * ·) (fun _ => zero_mul _) (fun _ => mul_zero _)
    (by omega : 0 < d) hM (show Below T T d from ⟨fun _ _ _ => rfl,ht⟩) i
  rw [show mass c m d i = density c d i + form 4 m d i from rfl] at eq
  linear_combination eq

theorem products_of_balance (h : Balance c m F B) (hd : 2 ≤ d) (hu : d ≤ 4) :
    Products c d (factorsAt c m F B d) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i s
    have er := common_pair hd hu c m (radialTarget c)
      (fun _ _ => by simp [radialTarget]) i.val
    rw [show radialTarget c 0 0 = 0 by simp [radialTarget],mul_zero,add_zero] at er
    exact (h.radialEq s d hd hu i.val (by omega)).trans er
  · intro i s
    have el := common_pair hd hu c m (strengthPair c)
      (fun j hj => by simp [strengthPair,term,ψ,conv,hj]) i.val
    rw [show strengthPair c 0 0 = 1 by simp [strengthPair,term,ψ,conv],mul_one] at el
    exact (h.pairEq s d hd hu i.val (by omega)).trans el
  · intro i s
    exact (h.volumeEq s (d-1) (by omega) (by omega) i.val (by omega)).trans
      (mass_low c m hu _ (by omega) i.val)
  · intro i s
    exact h.curlEq s (d-1) (by omega) (by omega) i.val (by omega)

end QSR.Projection.Gauged
