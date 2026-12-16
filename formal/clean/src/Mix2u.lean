import Guess2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

noncomputable def bound (b n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => Bool) true (fun i z => z && decide (digit n i ≤ b))

theorem bound_spec {b n t : ℕ} (g : bound b n t = true) (i : ℕ) (h : i<t) :
    digit n i ≤ b := by
  induction t with
  | zero => omega
  | succ t ih =>
    change (bound b n t && decide (digit n t ≤ b)) = true at g
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp g
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with eq|lt
    · subst i; exact of_decide_eq_true d
    exact ih a lt

noncomputable def bounded (b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun n _ _ rest => bound b n 62 && rest)
theorem bounded_spec {b : ℕ} {r : Raw} (g : bounded b r = true) : r.cap b := by
  induction r with
  | nil => trivial
  | node n u r ih =>
    change (bound b n 62 && bounded b r) = true at g
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp g
    exact ⟨bound_spec a,ih d⟩

noncomputable def valid (p : Data) : Bool := decide (p.s ≠ 0) && bounded p.b p.p

theorem free (e : Env O σ) (p : Data) (ok : valid p = true) :
    ∃ x : K, Mod O σ x p := by
  obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp ok
  have ns : p.s ≠ 0 := of_decide_eq_true hs
  refine ⟨p.p.meaning σ / ((p.s:K)*basis σ^p.d),lift e (fun _ => ⟨ns,bounded_spec hb,?_⟩)⟩
  rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr ns) (pow_ne_zero _ e.nz))]

noncomputable def mix (p q : Data) (k : ℕ) : Data :=
  squash (trim (q.mul (trim (((Data.atom 3).power k).mul p))))

def Product (p r : Data) : Prop :=
  ∀ {O : ValuationSubring K} {σ : ℕ → K} {x : K}, Env O σ → Mod O σ x p →
    ∃ v : K, Mod O σ (v*x) r

theorem product {r : Data} (p q : Data) (k : ℕ)
    (ok : valid q = true) (h : matchesU (mix p q k) r = true) : Product p r := by
  intro O σ x e a
  obtain ⟨v,b⟩ := free e q ok
  refine ⟨v*σ 3^k,?_⟩
  rw [←matchesU_spec _ _ h,mul_assoc]
  have c := (lift e ((Correct.atom σ 3).power k)).mul a e
  exact ((b.mul (c.trimmed e) e).trimmed e).squash e

theorem Product.join {r : Data} (a : Product p q) (b : Product p r) : Product p (q.plus r) := by
  intro O σ x e c
  obtain ⟨s,hs⟩ := a e c
  obtain ⟨t,ht⟩ := b e c
  exact ⟨s+t,by rw [add_mul];exact hs.plus ht⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.U2

