import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/- The two-variable norm argument for the terminal rows, after clearing
   constant denominators. No restrictions on roots or on multiplicities. -/
namespace QSRPaper

open Polynomial
open scoped Matrix

/-- Homogenized substitution in a linear equation. Even ℓ = 0 is allowed. -/
theorem homogeneousSubstitution {R : Type*} [CommRing R] (n : ℕ) (G : ℕ → R)
    (ℓ a x : R) (h : ℓ * x + a = 0) :
    (∑ i ∈ Finset.range (n+1), G i * (-a)^i * ℓ^(n-i)) =
      ℓ^n * ∑ i ∈ Finset.range (n+1), G i * x^i := by
  have h' : -a = ℓ * x := (eq_neg_of_add_eq_zero_left h).symm
  rw [h', Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  calc
    _ = (ℓ^i * ℓ^(n-i)) * (G i * x^i) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, he]

/-- The residue of the evaluation row at a common root is a left null vector. -/
theorem vanishingNorm {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (v : n → R) (i : n) (hv : v i = 1)
    (h : v ᵥ* M = 0) : M.det = 0 := by
  have e := congrArg (fun x : n → R => x ᵥ* M.adjugate) h
  change (v ᵥ* M) ᵥ* M.adjugate = (0 : n → R) ᵥ* M.adjugate at e
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at e
  simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, hv] using congrFun e i

section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma factorAtRoot (x : K) (p : ℤ[X]) (hn : p ≠ 0) (hx : aeval x p = 0) :
    ∃ r : ℤ[X], r ∣ p ∧ Irreducible r ∧ aeval x r = 0 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu => exact ((hu.map (aeval x)).ne_zero hx).elim
  | mul a i ha hi ih =>
    rw [map_mul] at hx
    rcases mul_eq_zero.mp hx with h|h
    · exact ⟨i,dvd_mul_right i a,hi,h⟩
    · obtain ⟨r,hr,hir,hxr⟩ := ih ha h
      exact ⟨r,dvd_mul_of_dvd_right hr i,hir,hxr⟩

private lemma rootDivides (x : K) (r q : ℤ[X]) (hi : Irreducible r)
    (hp : r.IsPrimitive) (hr : aeval x r = 0) (hq : aeval x q = 0) : r ∣ q := by
  by_cases hq0 : q = 0
  · rw [hq0]; exact dvd_zero _
  have hq' : aeval x q.primPart = 0 := by
    conv_lhs at hq => rw [q.eq_C_content_mul_primPart]
    rw [map_mul, aeval_C] at hq
    exact (mul_eq_zero.mp hq).resolve_left (by
      simpa using (mt content_eq_zero_iff.mp hq0))
  suffices r ∣ q.primPart by
    exact this.trans ⟨C q.content, by rw [mul_comm]; exact q.eq_C_content_mul_primPart⟩
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp q.isPrimitive_primPart).mpr
  by_contra h
  have ir := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hi
  have co := (ir.coprime_iff_not_dvd.mpr h).map (aeval (R := ℚ) x : ℚ[X] →ₐ[ℚ] K).toRingHom
  change IsCoprime (aeval x (r.map (algebraMap ℤ ℚ)))
    (aeval x (q.primPart.map (algebraMap ℤ ℚ))) at co
  rw [aeval_map_algebraMap, aeval_map_algebraMap, hr, hq'] at co
  obtain ⟨a,b,hab⟩ := co
  simp at hab

/-- After clearing denominators only the first degree has to survive reduction. -/
theorem oneDegree {F : Type*} [Field F] (f : ℤ →+* F) (p q : ℤ[X])
    (hn : p.map f ≠ 0) (hd : (p.map f).natDegree = p.natDegree)
    (hc : IsCoprime (p.map f) (q.map f)) (x : K)
    (hx : aeval x p = 0) (hy : aeval x q = 0) : False := by
  have hp : p ≠ 0 := by intro h; apply hn; simp [h]
  obtain ⟨r,hr,hi,hz⟩ := factorAtRoot x p hp hx
  have hrpos : r.natDegree ≠ 0 := by
    intro h
    have z : r.coeff 0 = 0 := by
      rw [eq_C_of_natDegree_eq_zero h, aeval_C] at hz
      simpa using hz
    exact hi.ne_zero (by rw [eq_C_of_natDegree_eq_zero h, z, map_zero])
  have hq := rootDivides x r q hi (hi.isPrimitive hrpos) hz hy
  have hunit := hc.isUnit_of_dvd' (Polynomial.map_dvd f hr) (Polynomial.map_dvd f hq)
  obtain ⟨u,hu⟩ := hr
  rw [hu, Polynomial.map_mul] at hn hd
  rw [hu] at hp
  have hnu := (mul_ne_zero_iff.mp hp).2
  have hmu := (mul_ne_zero_iff.mp hn).2
  rw [natDegree_mul hunit.ne_zero hmu, natDegree_eq_zero_of_isUnit hunit, zero_add,
      natDegree_mul hi.ne_zero hnu] at hd
  have le : (u.map f).natDegree ≤ u.natDegree := natDegree_map_le
  exact hrpos (by omega)
end
end QSRPaper
#print axioms QSRPaper.homogeneousSubstitution
#print axioms QSRPaper.vanishingNorm
#print axioms QSRPaper.oneDegree
