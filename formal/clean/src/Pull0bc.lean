import Laws0bc
import Code0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

noncomputable def invsq : Term55 := .inv (.pow (.atom 0) 2)
noncomputable def entry (i : ℕ) : Term55 :=
  if i=0 then invsq else if 2≤ i ∧ i≤16 ∨ 41≤ i ∧ i < 62 then .atom i else .lit 0
noncomputable def pull (σ : ℕ→K) (i : ℕ) := pval σ (entry i)
noncomputable def coder (i : ℕ) := runCode (entry i)

theorem pull_spec (nz : basis σ≠0) (p : Term55) :
    PackT.Correct σ (pval (pull σ) p) (Labels0au.run coder p) := by
  induction p with
  | atom i => exact pval_spec σ nz (entry i)
  | lit i => exact PackT.Correct.lit σ i
  | add _ _ f g => exact f.plus g
  | mul _ _ f g => exact f.mul g
  | neg _ f => exact f.neg
  | inv _ f => exact f.inverse nz
  | der _ _ => intro b; contradiction
  | sub p t f g =>
    change PackT.Correct σ (pval (pull σ) p-pval (pull σ) t) _
    rw [sub_eq_add_neg]
    exact f.plus g.neg
  | div p t f g =>
    change PackT.Correct σ (pval (pull σ) p/pval (pull σ) t) _
    rw [div_eq_mul_inv]
    exact f.mul (g.inverse nz)
  | pow _ n f => exact f.power n

noncomputable def check (p : Term55) (c j : ℕ) (d : PackT.Data) : Bool :=
  zeroCheck ((Labels0au.run coder p).plus
    (((runCode (.mul (Scale0at.slope c j) invsq)).mul d).neg))

theorem transfer (nz : basis σ≠0) {p : Term55} {c j : ℕ} {d : PackT.Data}
    (raw : PackT.Correct σ 0 d) (ok : check p c j d=true) : pval (pull σ) p=0 := by
  have g := (pull_spec nz p).plus (((pval_spec σ nz (.mul (Scale0at.slope c j) invsq)).mul raw).neg)
  rw [mul_zero,neg_zero,add_zero] at g
  exact zero_spec g nz ok

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
