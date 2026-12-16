import FiveProfileJet

/-! The degree-four pressure and pairing terms reduce to a single new
constant. No bound on the Y index and no normalization are required. -/
noncomputable section
namespace QSR.Projection.Gauged.Taylor
open Finset
variable {ι : Type*}

private theorem psi_off (d : Params ℝ ι) (n i : ℕ) (h : n ≠ 2) : ψ d n i = 0 := by
  simp [ψ, term, h]

private theorem square_off (d : Params ℝ ι) (n i : ℕ) (h : n ≠ 4) :
    conv (· * ·) (ψ d) (ψ d) n i = 0 := by
  apply sum_eq_zero
  intro m hm
  apply sum_eq_zero
  intro j _
  by_cases hm' : m = 2
  · simp only [psi_off d (n-m) _ (by omega), mul_zero]
  · simp only [psi_off d m _ hm', zero_mul]

private theorem times_psi (d : Params ℝ ι) (H : Series ℝ) (j : ℕ) :
    conv (· * ·) H (ψ d) 4 j = ∑ i ∈ range (j+1), H 2 i * ψ d 2 (j-i) := by
  unfold conv
  rw [sum_eq_single 2]
  · intro k _ hk
    apply sum_eq_zero
    intro i _
    simp only [psi_off d (4-k) _ (by omega), mul_zero]
  · simp

private theorem product_four (d : Params ℝ ι) (H : Series ℝ) (h0 : H 0 0 = 1)
    (ho : ∀ i, i ≠ 0 → H 0 i = 0) (u v w : ℝ) (j : ℕ) :
    conv (· * ·) H (t2 d u v w) 4 j = H 4 j * u +
      v * conv (· * ·) H (ψ d) 4 j + w * conv (· * ·) (ψ d) (ψ d) 4 j := by
  have z1 (i : ℕ) : t2 d u v w 1 i = 0 := by
    simp [t2,term,psi_off d 1 _ (by decide),square_off d 1 _ (by decide)]
  have z3 (i : ℕ) : t2 d u v w 3 i = 0 := by
    simp [t2,term,psi_off d 3 _ (by decide),square_off d 3 _ (by decide)]
  have z2 (i : ℕ) : t2 d u v w 2 i = v * ψ d 2 i := by
    simp [t2,term,square_off d 2 _ (by decide)]
  have z4 : t2 d u v w 4 j = w * conv (· * ·) (ψ d) (ψ d) 4 j := by
    simp [t2,term,psi_off d 4 _ (by decide)]
  have z0 (i : ℕ) : t2 d u v w 0 i = if i = 0 then u else 0 := by
    simp [t2,term,psi_off d 0 _ (by decide),square_off d 0 _ (by decide)]
  have front : (∑ i ∈ range (j+1), H 0 i * t2 d u v w 4 (j-i)) = t2 d u v w 4 j := by
    rw [sum_eq_single 0]
    · simp [h0]
    · intro i _ hi
      simp [ho i hi]
    · simp
  have back : (∑ i ∈ range (j+1), H 4 i * t2 d u v w 0 (j-i)) = H 4 j * u := by
    rw [sum_eq_single j]
    · simp [z0]
    · intro i hi h
      have := mem_range.mp hi
      simp [z0,show j-i ≠ 0 by omega]
    · simp
  have middle : (∑ i ∈ range (j+1), H 2 i * t2 d u v w 2 (j-i)) =
      v * conv (· * ·) H (ψ d) 4 j := by
    rw [times_psi, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [z2]
    ring
  unfold conv at ⊢
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
  change (∑ _ ∈ range 0, _) + (∑ i ∈ range (j+1), H 0 i * t2 d u v w 4 (j-i)) +
    (∑ i ∈ range (j+1), H 1 i * t2 d u v w 3 (j-i)) +
    (∑ i ∈ range (j+1), H 2 i * t2 d u v w 2 (j-i)) +
    (∑ i ∈ range (j+1), H 3 i * t2 d u v w 1 (j-i)) +
    (∑ i ∈ range (j+1), H 4 i * t2 d u v w 0 (j-i)) = _
  rw [front,middle,back,z4]
  simp only [range_zero, sum_empty,z1,z3,mul_zero,sum_const_zero,add_zero,zero_add]
  unfold conv
  ring

def target4 (d : Params ℝ ι) (m : Fin 5 → ℝ) (n3 : ℝ) (j : ℕ) : ℝ :=
  d.lam * form 4 m 4 j - c₁ d * form 4 d.f₄ 4 j -
  (d.n₂ - (c₁ d)^2) * conv (· * ·) (form 2 d.m₂) (ψ d) 4 j -
  2*d.C₂ * conv (· * ·) (form 2 d.p₂) (ψ d) 4 j -
  n3 * conv (· * ·) (ψ d) (ψ d) 4 j

theorem target4_eq (d : Params ℝ ι) (m : Fin 5 → ℝ) (p3 c3 : ℝ) (j : ℕ) :
    -(conv (· * ·) (mass d m) (t2 d (-d.lam-c₁ d) (d.n₂-(c₁ d)^2-2*d.C₂) p3) 4 j +
      conv (· * ·) (fluxI d m) (t2 d (c₁ d) (2*d.C₂) c3) 4 j) =
      target4 d m (p3 + c3 + 2 * c₁ d * d.C₂) j := by
  have hm : mass d m 4 j = form 4 m 4 j := by simp [mass,density,term,form]
  have hi : fluxI d m 4 j = form 4 d.f₄ 4 j + form 4 m 4 j := by
    simp [fluxI,current,density,ψ,term,form]
  have hm2 : conv (· * ·) (mass d m) (ψ d) 4 j =
      conv (· * ·) (form 2 d.m₂) (ψ d) 4 j := by
    simp only [times_psi]
    simp [mass,density,term,form]
  have hi2 : conv (· * ·) (fluxI d m) (ψ d) 4 j =
      conv (· * ·) (form 2 d.m₂) (ψ d) 4 j +
      conv (· * ·) (form 2 d.p₂) (ψ d) 4 j +
      c₁ d * conv (· * ·) (ψ d) (ψ d) 4 j := by
    simp only [times_psi, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ 2 <;> simp [fluxI,current,density,form,term,hi] <;> ring
  rw [product_four d (mass d m) (by simp [mass,density,term,form])
      (fun i hi => by simp [mass,density,term,form,hi]),
    product_four d (fluxI d m) (by simp [fluxI,current,density,ψ,term,form])
      (fun i hi => by simp [fluxI,current,density,ψ,term,form,hi]),hm,hi,hm2,hi2]
  unfold target4
  ring

end QSR.Projection.Gauged.Taylor
