import PinAspect
import PinMini

/-! A signed Kronecker test. The radix dominates the one-norm of the
combined terms before collection. All computations use the Lean kernel. -/
noncomputable section
namespace QSR.PinCert
open Finset

theorem signed {ι : Type} [Fintype ι] (c : ι → ℤ) (e : ι → ℕ) (b : ℕ)
    (small : (∑ i, (c i).natAbs) < b)
    (equation : (∑ i, c i * (b : ℤ) ^ e i) = 0)
    (f : ℕ → ℝ) : (∑ i, (c i : ℝ) * f (e i)) = 0 := by
  classical
  let digit (k : ℕ) := ∑ i, if e i = k then c i else (0:ℤ)
  let tail (k : ℕ) := ∑ i, if k ≤ e i then c i * (b:ℤ)^(e i-k) else 0
  have step (k : ℕ) : tail k = digit k + b * tail (k+1) := by
    unfold digit tail
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (e i) k with lt|eq|gt
    · simp [show ¬ k ≤ e i by omega,show ¬ k+1 ≤ e i by omega,lt.ne]
    · simp [eq]
    · simp only [if_pos gt.le,if_neg gt.ne', if_pos (show k+1 ≤ e i by omega), zero_add]
      rw [show e i - k = e i - (k+1) + 1 by omega,pow_succ]
      ring
  have zerod (k : ℕ) (h : tail k = 0) : digit k = 0 := by
    rw [step] at h
    have divides : (b : ℤ) ∣ digit k := ⟨-tail (k+1),by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h⟩
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
    have bound : |digit k| ≤ ∑ i, |c i| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      split <;> simp
    simp only [← Int.natCast_natAbs,← Nat.cast_sum,Int.ofNat_le] at bound
    exact bound.trans_lt small
  have zero (k : ℕ) : tail k = 0 := by
    induction k with
    | zero => simpa [tail] using equation
    | succ k ih =>
      have dz := zerod k ih
      rw [step,dz,zero_add] at ih
      exact (mul_eq_zero.mp ih).resolve_left (by exact_mod_cast (Nat.zero_le _ |>.trans_lt small).ne')
  let s := univ.image e
  calc
    _ = ∑ i, ∑ k ∈ s, if e i = k then (c i:ℝ)*f k else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq,if_pos (mem_image_of_mem e (mem_univ i))]
    _ = ∑ k ∈ s, (digit k : ℝ)*f k := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simp [digit,sum_mul,ite_mul]
    _ = 0 := by simp [fun k => zerod k (zero k)]

/-- An uncollected list of terms represented at the integer pack point
and at one arbitrary triple of real numbers. No bound is needed in y. -/
def Rep (b W V : ℕ) (h x y : ℝ) (d e m : ℕ) (z : ℤ) (w : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a i j k : ι → ℕ),
    (∀ t, i t ≤ d ∧ j t ≤ e) ∧
    ∃ c : ι → ℤ,
      (∑ t, (c t).natAbs) ≤ m ∧
      (∀ t, a t = i t + W*(j t + V*k t)) ∧
      (∑ t, c t*(b:ℤ)^(a t)) = z ∧
      (∑ t, (c t:ℝ)*h^(i t)*x^(j t)*y^(k t)) = w

variable {b W V : ℕ} {h x y : ℝ} {d e m d' e' m' : ℕ} {z z' : ℤ} {w w' : ℝ}

theorem Rep.zero (a : Rep b W V h x y d e m z w)
    (wd : d < W) (ve : e < V) (ms : m < b) (eq : z = 0) : w = 0 := by
  obtain ⟨ι,fi,r,i,j,k,bd,c,mc,code,z₀,w₀⟩ := a
  let f := fun l : ℕ => h^(l%W)*x^(l/W%V)*y^(l/W/V)
  have hz := signed c r b (mc.trans_lt ms) (z₀.trans eq) f
  rw [← w₀,← hz]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨h₁,h₂⟩ := bd t
  have iw := h₁.trans_lt wd
  have jv := h₂.trans_lt ve
  unfold f
  rw [code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt iw,
      Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt wd),Nat.div_eq_of_lt iw,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt jv,
      Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt ve),Nat.div_eq_of_lt jv,zero_add]
  ring

theorem Rep.add (a : Rep b W V h x y d e m z w) (a' : Rep b W V h x y d' e' m' z' w') :
    Rep b W V h x y (max d d') (max e e') (m+m') (z+z') (w+w') := by
  obtain ⟨ι,fi,r,i,j,k,bd,c,mc,code,z₀,w₀⟩ := a
  obtain ⟨τ,gi,s,l,n,p,bd',g,mg,code',z₁,w₁⟩ := a'
  refine ⟨ι ⊕ τ,inferInstance,Sum.elim r s,Sum.elim i l,Sum.elim j n,Sum.elim k p,
    ?_,Sum.elim c g,?_,?_,?_,?_⟩
  · rintro (t|t)
    · exact ⟨(bd t).1.trans (le_max_left ..),(bd t).2.trans (le_max_left ..)⟩
    · exact ⟨(bd' t).1.trans (le_max_right ..),(bd' t).2.trans (le_max_right ..)⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add mc mg
  · rintro (t|t)
    · exact code t
    · exact code' t
  · simp [Fintype.sum_sum_type,z₀,z₁]
  · simp [Fintype.sum_sum_type,w₀,w₁]

theorem Rep.mul (a : Rep b W V h x y d e m z w) (a' : Rep b W V h x y d' e' m' z' w') :
    Rep b W V h x y (d+d') (e+e') (m*m') (z*z') (w*w') := by
  obtain ⟨ι,fi,r,i,j,k,bd,c,mc,code,z₀,w₀⟩ := a
  obtain ⟨τ,gi,s,l,n,p,bd',g,mg,code',z₁,w₁⟩ := a'
  refine ⟨ι × τ,inferInstance,fun t => r t.1 + s t.2,fun t => i t.1 + l t.2,
    fun t => j t.1 + n t.2,fun t => k t.1 + p t.2,
    fun t => ⟨add_le_add (bd _).1 (bd' _).1,add_le_add (bd _).2 (bd' _).2⟩,
    fun t => c t.1*g t.2,?_,?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type, Int.natAbs_mul, ← sum_mul_sum]
    exact Nat.mul_le_mul mc mg
  · intro t
    simp only [code,code']
    ring
  · rw [Fintype.sum_prod_type,← z₀,← z₁,sum_mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
    rw [pow_add]
    ring
  · rw [Fintype.sum_prod_type,← w₀,← w₁,sum_mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
    simp only [pow_add,Int.cast_mul]
    ring

theorem Rep.term (i j k : ℕ) (a : ℤ) :
    Rep b W V h x y i j a.natAbs (a*(b:ℤ)^(i+W*(j+V*k))) ((a:ℝ)*h^i*x^j*y^k) := by
  refine ⟨Unit,inferInstance,fun _ => i+W*(j+V*k),fun _ => i,fun _ => j,fun _ => k,
    fun _ => ⟨le_rfl,le_rfl⟩,fun _ => a,?_,fun _ => rfl,?_,?_⟩ <;> simp

end QSR.PinCert
