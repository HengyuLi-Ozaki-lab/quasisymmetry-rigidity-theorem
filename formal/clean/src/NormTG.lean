import CheckRTF
import CheckHTF
import FoldTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTG
open FaceZ





open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


noncomputable def base (j : ℕ) : Term55 := .atom (j+4)

noncomputable def plug (j : ℕ) : Term55 :=
  if j<18 then base j else
  if j<22 then .div (.mul (.pow (.atom 1) (j-18)) (base j)) (.atom 0) else
  if j<26 then .div (.mul (.pow (.atom 1) (j-22)) (base j)) (.atom 2) else
  if j=26 then .inv (.atom 0) else
  if j=27 then .mul (.atom 1) (.atom 0) else
  if j=28 then .div (.atom 2) (.atom 0) else
  if j=29 then .div (.atom 1) (.atom 2) else base j

noncomputable def factor (n : ℕ) : Term55 :=
  .div (.div (.pow (.atom 1) n) (.atom 0)) (.atom 2)

noncomputable def certify (p q : Expr68) (n : ℕ) :=
    PackT.zeroCheck ((runCode (q.term plug)).plus
      ((runCode (factor n)).mul (runCode (p.term base))).neg)

noncomputable def basisAt (σ : ℕ → K) (E S M : K) (j : ℕ) :=
  if j=0 then S else if j=1 then E else if j=2 then M else σ (j-4)

noncomputable def applyScale (σ : ℕ → K) (E S M : K) (j : ℕ) :=
  if j<18 then σ j else
  if j<22 then E^(j-18)*σ j/S else
  if j<26 then E^(j-22)*σ j/M else
  if j=26 then S⁻¹ else
  if j=27 then E*S else
  if j=28 then M/S else
  if j=29 then E/M else σ j

theorem term_read (σ : ℕ → K) (s : ℕ → Term55) (p : Expr68) :
    term σ (p.term s) = p.read (fun j => term σ (s j)) := by
  induction p with
  | lit | atom => rfl
  | neg _ z => exact congrArg Neg.neg z
  | add _ _ s t => exact congrArg₂ (·+·) s t
  | mul _ _ s t => exact congrArg₂ (·*·) s t
  | pow _ n z => exact congrArg (fun v => v^n) z

theorem base_eval (σ : ℕ → K) (E S M : K) :
    (fun j => term (basisAt σ E S M) (base j)) = σ := by
  funext j
  change basisAt σ E S M (j+4)=σ j
  simp [basisAt]

theorem plug_eval (σ : ℕ → K) (E S M : K) :
    (fun j => term (basisAt σ E S M) (plug j)) = applyScale σ E S M := by
  have a := congrFun (base_eval σ E S M)
  funext j
  by_cases l : j≤29
  · interval_cases j <;> rfl
  rw [plug,applyScale]
  split_ifs <;> first | exact a j | omega

theorem normalize {p q : Expr68} {n : ℕ} {σ : ℕ → K} (E : K) {S M : K}
    (ns : S≠0) (nm : M≠0) (val : p.read σ=0) (ok : certify p q n=true) :
    q.read (applyScale σ E S M)=0 := by
  let ρ := basisAt σ E S M
  have nz : PackT.basis ρ≠0 := mul_ne_zero ns nm
  have left := term_spec ρ nz (q.term plug)
  have right := (term_spec ρ nz (factor n)).mul (term_spec ρ nz (p.term base))
  have u := PackT.zero_spec (left.plus right.neg) nz ok
  unfold ρ at u
  rw [term_read,term_read,base_eval,plug_eval,val,mul_zero,neg_zero,add_zero] at u
  exact u

theorem actualR (r : Remaining) (rows : FieldRows h r) :
    origR.read (old h r)=0 := by
  have o := (runCode_spec h r (origR.term entry)).plus (correctLower r rows).neg
  have a := PackT.zero_spec o (PackT.basis_ne h r) baseR
  rw [neg_zero,add_zero,raw_read] at a
  exact a

theorem actualH (r : Remaining) (rows : FieldRows h r) :
    origH.read (old h r)=0 := by
  have o := (runCode_spec h r (origH.term entry)).plus (liftH_ok r rows).neg
  have a := PackT.zero_spec o (PackT.basis_ne h r) baseH
  rw [neg_zero,add_zero,raw_read] at a
  exact a

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
