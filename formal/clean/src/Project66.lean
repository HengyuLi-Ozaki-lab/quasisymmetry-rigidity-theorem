import Filter66

/-! Extract the exact numerator of a selected layer.  The original
packed denominator is unchanged by selecting a collection of monomials. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {σ : ℕ → F} {p : Pack.Data} {n b d j : ℕ} {f : Form66}

theorem Form66.code_spec (ρ : ℕ → F) (g : Form66) : Correct ρ (g.eval ρ) g.code := by
  induction g with
  | atom i => exact Correct.atom _ _
  | lit z =>
    intro _
    refine ⟨one_ne_zero,?_,?_⟩
    · change Raw.cap 0 (Raw.cons 0 z .nil)
      unfold Raw.cons
      split
      · trivial
      · exact ⟨good_zero,trivial⟩
    · change Raw.meaning ρ (Raw.cons 0 z .nil) = (z:F) * ((1:ℕ):F) * basis ρ ^ 0
      rw [Raw.cons_spec,value_zero]
      change (z:F)*1 + 0 = _
      simp
  | mul _ _ a b => exact a.mul b
  | add _ _ a b => exact a.plus b
  | pow _ i a => exact a.power i

theorem keep66_cap {a : Raw} {l : ℕ} (cap : a.cap l) :
    (keep66 n b d j a).cap l := by
  induction a with
  | nil => trivial
  | node m z a ih =>
    change Raw.cap l (if selects66 n b d j m then .node m z (keep66 n b d j a)
      else keep66 n b d j a)
    split
    · exact ⟨cap.1,ih cap.2⟩
    · exact ih cap.2

variable [CharZero F]

theorem same66_spec (cap : p.p.cap p.b) (s : p.s ≠ 0) (ne : Pack.basis σ ≠ 0)
    (ok : p.ok = true) (test : same66 n b d j p f = true) :
    (keep66 n b d j p.p).meaning σ = f.eval σ * (p.s:F) * Pack.basis σ ^ p.d := by
  let v := (keep66 n b d j p.p).meaning σ / ((p.s:F)*Pack.basis σ^p.d)
  have nz : (p.s:F)*Pack.basis σ^p.d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr s) (pow_ne_zero _ ne)
  have pr : Correct σ v (project66 n b d j p) := by
    intro _
    refine ⟨s,keep66_cap cap,?_⟩
    change (keep66 n b d j p.p).meaning σ = v * (p.s:F) * Pack.basis σ ^ p.d
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ nz).symm
  have eq : v = f.eval σ := by
    have z := zero_spec (pr.plus (Form66.code_spec σ f).neg) ne test
    rw [← sub_eq_add_neg] at z
    exact sub_eq_zero.mp z
  rw [← eq]
  exact (pr ok).2.2

end QSR.Integration.Ord.AxisField.Fast
