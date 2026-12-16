import Radix2iK

noncomputable section
namespace QSR.Integration.RankI
open Polynomial
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000

private theorem weight_over {q : ℤ[X]} {s : Finset ℕ} (h : q.support ⊆ s) :
    weight2iK q = ∑ i ∈ s, (q.coeff i).natAbs := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.not_mem_support_iff.mp hi]
  rfl

private theorem weight_add (q r : ℤ[X]) :
    weight2iK (q+r) ≤ weight2iK q + weight2iK r := by
  rw [weight_over (Polynomial.support_add (p:=q) (q:=r)),
    weight_over (Finset.subset_union_left (s₁:=q.support) (s₂:=r.support)),
    weight_over (Finset.subset_union_right (s₁:=q.support) (s₂:=r.support)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

private theorem weight_monomial (i : ℕ) (n : ℤ) :
    weight2iK (monomial i n) = n.natAbs := by
  rw [weight_over (Polynomial.support_monomial' i n),Finset.sum_singleton,
    coeff_monomial_same]

private theorem weight_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) :
    weight2iK (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weight2iK (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [weight2iK]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (weight_add _ _).trans (Nat.add_le_add_left ih _)

private theorem weight_mul (q r : ℤ[X]) :
    weight2iK (q*r) ≤ weight2iK q * weight2iK r := by
  have expand : q*r = ∑ i ∈ q.support, ∑ j ∈ r.support,
      monomial (i+j) (q.coeff i*r.coeff j) := by
    calc
      q*r = (∑ i ∈ q.support, monomial i (q.coeff i)) *
          ∑ j ∈ r.support, monomial j (r.coeff j) := congrArg₂ (·*·) q.as_sum_support r.as_sum_support
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum,monomial_mul_monomial]
  rw [expand]
  apply (weight_sum _ _).trans
  unfold weight2iK
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (weight_sum _ _).trans
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [weight_monomial,Int.natAbs_mul])

variable {F : Type*} [Field F] {p x y : F} {b d : ℕ} {n m : ℤ}

theorem Lift.add (u : Lift p b n x) (v : Lift p d m y) :
    Lift p (b+d) (n+m) (x+y) := by
  obtain ⟨q,hq,eq,fq⟩ := u
  obtain ⟨r,hr,er,fr⟩ := v
  refine ⟨q+r,(weight_add _ _).trans (Nat.add_le_add hq hr),?_,?_⟩
  · rw [eval_add,eq,er]
  · rw [eval₂_add,fq,fr]

theorem Lift.mul (u : Lift p b n x) (v : Lift p d m y) :
    Lift p (b*d) (n*m) (x*y) := by
  obtain ⟨q,hq,eq,fq⟩ := u
  obtain ⟨r,hr,er,fr⟩ := v
  refine ⟨q*r,(weight_mul _ _).trans (Nat.mul_le_mul hq hr),?_,?_⟩
  · rw [eval_mul,eq,er]
  · rw [eval₂_mul,fq,fr]

theorem Lift.lit (p : F) (n : ℤ) : Lift p n.natAbs n (n:F) := by
  refine ⟨C n,le_of_eq (weight_monomial 0 n),eval_C,?_⟩
  rw [eval₂_C]
  rfl

theorem Lift.indet (p : F) : Lift p 1 radix p := by
  exact ⟨X,le_of_eq (weight_monomial 1 1),eval_X,eval₂_X _ _⟩

private theorem coeff_le_weight (q : ℤ[X]) (i : ℕ) :
    (q.coeff i).natAbs ≤ weight2iK q := by
  by_cases hi : i ∈ q.support
  · exact Finset.single_le_sum (f:=fun j => (q.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.not_mem_support_iff.mp hi]
    exact Nat.zero_le _

/-- At the first nonzero degree of the quotient by X - C radix, the original
coefficient is a nonzero multiple of the radix. -/
private theorem zero_at_radix {q : ℤ[X]} (hq : weight2iK q < (2:ℕ)^384)
    (ev : q.eval radix = 0) : q = 0 := by
  obtain ⟨r,hr⟩ := (Polynomial.dvd_iff_isRoot (p:=q) (a:=radix)).mpr ev
  by_cases zr : r = 0
  · rw [hr,zr,mul_zero]
  have low : (X*r).coeff r.natTrailingDegree = 0 := by
    cases e : r.natTrailingDegree with
    | zero => exact coeff_X_mul_zero _
    | succ i =>
      rw [coeff_X_mul]
      exact coeff_eq_zero_of_lt_natTrailingDegree (by rw [e]; exact Nat.lt_succ_self _)
  have first : (q.coeff r.natTrailingDegree).natAbs = radix.natAbs * r.trailingCoeff.natAbs := by
    rw [hr,sub_mul,coeff_sub,low,coeff_C_mul,zero_sub,Int.natAbs_neg,Int.natAbs_mul]
    rfl
  have large : (2:ℕ)^384 ≤ (q.coeff r.natTrailingDegree).natAbs := by
    rw [first]
    have positive := Int.natAbs_pos.mpr (trailingCoeff_nonzero_iff_nonzero.mpr zr)
    have exactRadix : radix.natAbs = (2:ℕ)^384 := by decide +kernel
    rw [exactRadix]
    exact Nat.le_mul_of_pos_right _ positive
  exact False.elim (not_lt_of_ge (large.trans (coeff_le_weight _ _)) hq)

theorem Lift.cancel (u : Lift p b n x) (hb : b < (2:ℕ)^384) (hn : n=0) : x=0 := by
  obtain ⟨q,hq,eq,fq⟩ := u
  have z := zero_at_radix (lt_of_le_of_lt hq hb) (eq.trans hn)
  rw [←fq,z,eval₂_zero]

theorem Lift.nonzero [CharZero F] [Algebra ℂ F]
    (u : Lift p b n x) (hp : Transcendental ℂ p) (hn : n≠0) : x≠0 := by
  obtain ⟨q,_,eq,fq⟩ := u
  have tr : Transcendental ℤ p :=
    hp.restrictScalars (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)
  intro hx
  have z := transcendental_iff.mp tr q (show aeval p q=0 from fq.trans hx)
  apply hn
  rw [←eq,z,eval_zero]

end QSR.Integration.RankI
