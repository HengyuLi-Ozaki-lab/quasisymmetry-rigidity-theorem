import RawT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}


noncomputable def unitCode : ℕ := 1 + 65536^2
noncomputable def basis (σ : ℕ → F) : F := σ 0 * σ 2

structure Data where
  ok : Bool
  b : ℕ
  d : ℕ
  s : ℕ
  p : Raw

def Correct (σ : ℕ → F) (x : F) (a : Data) : Prop :=
  a.ok = true → a.s ≠ 0 ∧ a.p.cap a.b ∧ a.p.meaning σ = x * (a.s:F) * (basis σ)^a.d

theorem shift (σ : ℕ → F) (n : ℕ) (lt : n*2 < 65536) :
    Good (n*2) (n*unitCode) ∧ value σ (n*unitCode) = (basis σ)^n := by
  induction n with
  | zero => simpa only [zero_mul,pow_zero,value_zero] using
      And.intro good_zero (value_zero σ)
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have c : Good 2 unitCode :=
      good_add (good_atom 0 (by decide)) (good_atom 2 (by decide)) (by decide)
    have d : value σ unitCode = basis σ := by
      change value σ (65536^0+65536^2) = _
      rw [value_add σ (good_atom 0 (by decide)) (good_atom 2 (by decide)) (by decide),
        value_atom σ 0 (by decide),value_atom σ 2 (by decide)]
      rfl
    rw [Nat.succ_mul,Nat.succ_mul,pow_succ]
    exact ⟨good_add a c (by omega),(value_add σ a c (by omega)).trans (by rw [b,d])⟩

end QSR.Integration.Ord.AxisField.Lower.PackT
