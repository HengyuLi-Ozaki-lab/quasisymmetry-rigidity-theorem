import OpsT1

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.Scale2s
set_option maxRecDepth 100000
set_option maxHeartbeats 7000000
variable {F : Type} [Field F]

noncomputable def wt (i : ℕ) : ℕ :=
  if 42 ≤ i ∧ i ≤ 45 then i-41 else if 52 ≤ i ∧ i ≤ 55 then i-51 else 0
noncomputable def wtSum (n : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i w => w + wt i * digit n i)
noncomputable def slot (σ : ℕ → F) (e : F) (i : ℕ) : F :=
  if i = 0 ∨ i = 2 then 1 else e ^ wt i * σ i

theorem value_slot (σ : ℕ → F) (e : F) (n : ℕ) :
    σ 0 ^ digit n 0 * σ 2 ^ digit n 2 * value (slot σ e) n =
      e ^ wtSum n 62 * value σ n := by
  have step (i : ℕ) :
      (if i = 0 then σ 0 ^ digit n 0 else 1) * (if i = 2 then σ 2 ^ digit n 2 else 1) *
        (slot σ e i) ^ digit n i = e ^ (wt i * digit n i) * (σ i) ^ digit n i := by
    by_cases a : i = 0
    · subst i
      simp [slot,wt]
    by_cases b : i = 2
    · subst i
      simp [slot,wt]
    simp [slot,a,b,mul_pow,pow_mul]
  have w (k : ℕ) : (∏ i ∈ Finset.range k, e ^ (wt i * digit n i)) = e ^ wtSum n k := by
    induction k with
    | zero => change _ = e ^ 0; simp
    | succ k ih =>
      rw [Finset.prod_range_succ,ih,←pow_add]
      rfl
  have p := Finset.prod_congr (s₁:=Finset.range 62) rfl (fun i _ => step i)
  simp only [Finset.prod_mul_distrib,w] at p
  simpa [value,Finset.prod_ite_eq',Finset.mem_range] using p

noncomputable def kt (d n : ℕ) : ℕ := (digit n 0 + 10 - d)/2
noncomputable def atn (d n : ℕ) : ℕ := digit n 2 + 3 - d
noncomputable def good (m d n : ℕ) : Bool :=
  let l := kt d n
  decide (digit n 0+10=2*l+d ∧ digit n 2+3=atn d n+d ∧ wtSum n 62+l ≤ m+5)

noncomputable def block (ρ : ℕ → F) (e t a : F) (m d n : ℕ) : F :=
  e^(m+5-(wtSum n 62+kt d n)) * t^kt d n * a^atn d n * value ρ n

theorem block_eq (σ : ℕ → F) (e : F) (m d n : ℕ) (ok : good m d n = true) :
    basis σ ^ d * block (slot σ e) e (e*σ 0^2) (σ 2) m d n =
      e^m * (e*σ 0^2)^5 * σ 2^3 * value σ n := by
  unfold good at ok
  try dsimp only at ok
  obtain ⟨hk,ha,le⟩ := of_decide_eq_true ok
  have eh : e^(m+5-(wtSum n 62 + kt d n)) * e^kt d n * e^wtSum n 62 = e^(m+5) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  unfold block basis
  calc
    _ = e^(m+5-(wtSum n 62 + kt d n)) * e^kt d n *
        σ 0^(2*kt d n+d) * σ 2^(atn d n+d) * value (slot σ e) n := by
          rw [pow_add _ (2*kt _ _),pow_mul,pow_add _ (atn _ _),mul_pow,mul_pow]
          ring
    _ = e^(m+5-(wtSum n 62 + kt d n)) * e^kt d n * (σ 0^10 * σ 2^3) *
        (σ 0 ^ digit n 0 * σ 2 ^ digit n 2 * value (slot σ e) n) := by
          rw [←hk,←ha,pow_add _ (digit _ 0),pow_add _ (digit _ 2)]
          ring
    _ = _ := by rw [value_slot]; rw [←mul_assoc, mul_right_comm _ (σ 0^10*σ 2^3),eh]; ring

noncomputable def allGood (m d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun n _ _ rest => good m d n && rest)
noncomputable def sum (ρ : ℕ → F) (e t a : F) (m d : ℕ) : Raw → F :=
  @Raw.rec (fun _ => F) 0 (fun n u _ rest => (u:F) * block ρ e t a m d n + rest)

theorem sum_eq (σ : ℕ → F) (e : F) (m d : ℕ) (r : Raw) (ok : allGood m d r = true) :
    basis σ ^ d * sum (slot σ e) e (e*σ 0^2) (σ 2) m d r =
      e^m * (e*σ 0^2)^5 * σ 2^3 * r.meaning σ := by
  induction r with
  | nil => change _ * (0:F) = _ * (0:F);simp
  | node n u p ih =>
    change (good m d n && allGood m d p) = true at ok
    obtain ⟨hd,tl⟩ := Bool.and_eq_true_iff.mp ok
    change _ * ((u:F)*block (slot σ e) e (e*σ 0^2) (σ 2) m d n +
      sum (slot σ e) e (e*σ 0^2) (σ 2) m d p) = _
    rw [mul_add,mul_left_comm _ (u:F),block_eq σ e m d n hd,ih tl,Raw.mn]
    ring

noncomputable def normalized (σ : ℕ → F) (e : F) (m : ℕ) (r : Data) : F :=
  sum (slot σ e) e (e*σ 0^2) (σ 2) m r.d r.p

theorem normalized_eq {σ : ℕ → F} (e : F) {x : F} {r : Data} (m : ℕ)
    (c : Correct σ x r) (nz : basis σ ≠ 0) (ok : (r.ok && allGood m r.d r.p) = true) :
    normalized σ e m r = (r.s:F) * (e*σ 0^2)^5 * σ 2^3 * e^m * x := by
  obtain ⟨ok₁,ok₂⟩ := Bool.and_eq_true_iff.mp ok
  have eq := sum_eq σ e m r.d r.p ok₂
  rw [(c ok₁).2.2] at eq
  apply mul_left_cancel₀ (pow_ne_zero r.d nz)
  unfold normalized
  rw [eq]
  ring

end QSR.Integration.Ord.AxisField.Lower.PackT.Scale2s
