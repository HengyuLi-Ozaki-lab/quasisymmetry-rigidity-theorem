import FifthSparseEnv

/-! Reification of tables of integer coefficients in the 30-variable environment.
The second rule applies even when the table evaluated at the origin of the two
conic variables has nonzero positive degrees in those variables. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four Four.Sparse

def packed (p : Poly) : Frac := ⟨p,Sparse.unit⟩

theorem good_eval (r : Env) (q : Poly) : Sparse.Good r (ev r q) (packed q) := by
  simp [Sparse.Good,packed,Sparse.weight,Sparse.unit,r.one]

def withoutUV : Poly → Poly
  | [] => []
  | (k,a)::xs =>
    if Nat.beq (k%2) 0 then withoutUV xs
    else if Nat.beq (k%3) 0 then withoutUV xs else (k,a)::withoutUV xs

variable (c M t u v : ℝ) (z : High) (e : Extra)

theorem fixed_key (k : ℕ) (h2 : k%2 ≠ 0) (h3 : k%3 ≠ 0) :
    (env5 c M t u v z e).val k = (env5 c M t 0 0 z e).val k := by
  have hk : k ≠ 0 := by intro h; rw [h] at h2; exact h2 rfl
  simp only [env5,buildEnv,if_neg hk]
  apply Finsupp.prod_congr
  intro i hi
  rw [Nat.support_factorization] at hi
  have hd := (Nat.mem_primeFactors.mp hi).2.1
  have i2 : i ≠ 2 := by rintro rfl; exact h2 (Nat.mod_eq_zero_of_dvd hd)
  have i3 : i ≠ 3 := by rintro rfl; exact h3 (Nat.mod_eq_zero_of_dvd hd)
  simp only [coords5,if_neg i2,if_neg i3]

theorem ev_withoutUV (q : Poly) :
    ev (env5 c M t u v z e) (withoutUV q) = ev (env5 c M t 0 0 z e) q := by
  induction q with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨k,a⟩ := item
    rw [withoutUV,ev]
    split
    next h =>
      have h2 := Nat.eq_of_beq_eq_true h
      have hz : (env5 c M t 0 0 z e).val k = 0 := by
        calc
          _ = (env5 c M t 0 0 z e).val (2*(k/2)) := congrArg _ (by omega)
          _ = 0 := by rw [(env5 c M t 0 0 z e).mul,var2,zero_mul]
      rw [hz,mul_zero,zero_add,ih]
    next h =>
      have h2 : k%2 ≠ 0 := by simpa only [Nat.beq_eq] using h
      split
      next h' =>
        have h3 := Nat.eq_of_beq_eq_true h'
        have hz : (env5 c M t 0 0 z e).val k = 0 := by
          calc
            _ = (env5 c M t 0 0 z e).val (3*(k/3)) := congrArg _ (by omega)
            _ = 0 := by rw [(env5 c M t 0 0 z e).mul,var3,zero_mul]
        rw [hz,mul_zero,zero_add,ih]
      next h' =>
        have h3 : k%3 ≠ 0 := by simpa only [Nat.beq_eq] using h'
        rw [ev,ih,fixed_key c M t u v z e k h2 h3]

theorem good_center (q : Poly) :
    Sparse.Good (env5 c M t u v z e) (ev (env5 c M t 0 0 z e) q) (packed (withoutUV q)) := by
  rw [← ev_withoutUV c M t u v z e q]
  exact good_eval _ _

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
