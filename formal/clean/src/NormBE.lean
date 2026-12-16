import JudgeBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

noncomputable def replace (j : ℕ) : Form65 :=
  if j=9 then (.mul (.mul (.lit (-1)) (.mul (powHW1j (.atom 2) 2) (.atom 9))) (.mul (.atom 10) (.mul (powHW1j (.atom 13) 2) (.atom 14)))) else
  if j=10 then (.mul (.mul (.lit (2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14)))) else
  if j=11 then (.mul (.mul (.lit (-4)) (.mul (powHW1j (.atom 2) 2) (.atom 10))) (.mul (.atom 11) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))) else
  if j=12 then (.mul (.mul (.lit (-1)) (.mul (powHW1j (.atom 2) 2) (.atom 10))) (.mul (.atom 12) (.mul (powHW1j (.atom 13) 2) (powHW1j (.atom 14) 2)))) else
  if j=13 then (.mul (.lit (2)) (.atom 13)) else
  .atom j

noncomputable def move (j : ℕ) : Form65 :=
  if j=9 then (.add (.add (.mul (.mul (.lit (4)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-8)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.lit (1)) (.atom 9))
    (.add (.mul (.lit (1)) (.atom 10))
    (.lit (-2))))) else
  if j=11 then (.add (.add (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (16)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.lit (-3)) (.atom 10))
    (.add (.mul (.lit (1)) (.atom 11))
    (.lit (4))))) else
  if j=12 then (.add (.add (.add (.mul (.mul (.lit (-40)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 2) (.mul (.atom 10) (.atom 13))))
    (.mul (.mul (.lit (80)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 2) (.atom 13)))))
    (.add (.mul (.mul (.lit (6)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-8)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit (-8)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (2)) (.atom 10)))
    (.add (.mul (.lit (1)) (.atom 12))
    (.lit (-4))))) else
  .atom j


noncomputable def identityCheck (z : Form65) :=
  z.code.ok && Pack.empty (imag131 z.code.p)

theorem identityTrue {f : Form65} (q : σ 0^2= -1) (s : identityCheck f=true) :
    f.eval σ=0 := by
  obtain ⟨i,e⟩ := Bool.and_eq_true_iff.mp s
  have z : imag131 f.code.p=.nil := by
    cases h : imag131 f.code.p with
    | nil => rfl
    | node => rw [h] at e;exact False.elim (Bool.false_ne_true e)
  rw [←form_code131 _ _ i,←imag_spec131 q,z]
  rfl

noncomputable def place (f : ℕ → Form65) (σ : ℕ → K) (j : ℕ) := (f j).eval σ

theorem rewriteRaw (f y : Form65) (d k : ℕ) (hs : σ 0^2= -1)
    (ok : identityCheck (subHW1j (mapForm replace f)
      (.mul (.mul (powHW1j (.atom 13) d) (powHW1j (.atom 10) k)) y))=true) :
    f.eval (place replace σ)=(σ 13)^d*(σ 10)^k*y.eval σ := by
  have z := identityTrue hs ok
  rw [subHW1j_eval,evalMap,mul_evalHW1j,mul_evalHW1j,
    powHW1j_eval,powHW1j_eval,atom_evalHW1j,atom_evalHW1j,sub_eq_zero] at z
  exact z

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
