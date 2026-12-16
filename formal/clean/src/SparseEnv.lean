import SparseKey

/-! A monomial is encoded by the product of its prime labels. The unused
labels receive zero. Label 1 is the constant monomial and label 0 is
absorbing. No nonvanishing hypothesis on the assigned coordinates is needed. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

noncomputable def buildEnv (f : ℕ → ℝ) : Env where
  val n := if n = 0 then 0 else n.factorization.prod (fun p k => f p ^ k)
  one := by simp
  mul := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [if_neg ha,if_neg hb,if_neg (mul_ne_zero ha hb),Nat.factorization_mul ha hb]
    exact Finsupp.prod_add_index' (fun p => pow_zero (f p)) (fun p i j => pow_add (f p) i j)

theorem env_prime (f : ℕ → ℝ) (p : ℕ) (h : Nat.Prime p) : (buildEnv f).val p = f p := by
  simp only [buildEnv,if_neg h.ne_zero,h.factorization]
  rw [Finsupp.prod_single_index (h:=fun (q k : ℕ) => f q ^ k) (pow_zero _),pow_one]

noncomputable def «variables» (c M t u v : ℝ) (z : High) : Env :=
  buildEnv fun
    | 2 => v
    | 3 => u
    | 5 => c
    | 7 => M
    | 11 => t
    | 13 => z.B
    | 17 => z.b
    | 19 => z.d
    | 23 => z.h2
    | 29 => z.j30
    | 31 => z.j21
    | 37 => z.j12
    | 41 => z.j03
    | 43 => z.f40
    | 47 => z.f31
    | 53 => z.f22
    | 59 => z.f13
    | 61 => z.f04
    | _ => 0

theorem v2 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 2 = v := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v3 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 3 = u := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v5 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 5 = c := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v7 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 7 = M := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v11 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 11 = t := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v13 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 13 = z.B := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v17 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 17 = z.b := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v19 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 19 = z.d := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v23 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 23 = z.h2 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v29 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 29 = z.j30 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v31 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 31 = z.j21 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v37 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 37 = z.j12 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v41 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 41 = z.j03 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v43 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 43 = z.f40 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v47 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 47 = z.f31 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v53 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 53 = z.f22 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v59 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 59 = z.f13 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

theorem v61 (c M t u v : ℝ) (z : High) : («variables» c M t u v z).val 61 = z.f04 := by
  rw [«variables»,env_prime _ _ (by norm_num)]

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
