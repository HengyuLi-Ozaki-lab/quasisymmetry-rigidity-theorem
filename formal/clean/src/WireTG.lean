import BundleTG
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


noncomputable def plugFirst (j : ℕ) : Term55 :=
  if 22≤j ∧ j<26 then .div (.mul (.pow (.atom 1) (j-22)) (base j)) (.atom 0)
  else plug j

noncomputable def factorFirst : Term55 :=
    .div (.div (.pow (.atom 1) 2) (.atom 0)) (.atom 0)

noncomputable def certifyFirst (p q : Expr68) :=
    PackT.zeroCheck ((runCode (q.term plugFirst)).plus
      ((runCode factorFirst).mul (runCode (p.term base))).neg)

theorem plugFirst_eval (σ : ℕ → K) (E S : K) :
    (fun j => term (basisAt σ E S S) (plugFirst j)) = applyScale σ E S S := by
  funext j
  rw [plugFirst]
  split
  · rename_i c
    obtain ⟨l,u⟩ := c
    interval_cases j <;> rfl
  exact congrFun (plug_eval σ E S S) j

theorem normalizeFirst {p q : Expr68} {σ : ℕ → K} (E : K) {S : K}
    (ns : S≠0) (val : p.read σ=0) (ok : certifyFirst p q=true) :
    q.read (applyScale σ E S S)=0 := by
  let ρ := basisAt σ E S S
  have nz : PackT.basis ρ≠0 := mul_ne_zero ns ns
  have left := term_spec ρ nz (q.term plugFirst)
  have right := (term_spec ρ nz factorFirst).mul (term_spec ρ nz (p.term base))
  have u := PackT.zero_spec (left.plus right.neg) nz ok
  unfold ρ at u
  rw [term_read,term_read,base_eval,plugFirst_eval,val,mul_zero,neg_zero,add_zero] at u
  exact u

noncomputable def completed (j : ℕ) : Term55 := (project j).term base

noncomputable def test (p q : Expr68) :=
    PackT.zeroCheck ((runCode (p.term completed)).plus (runCode (q.term base)).neg)

theorem expr2 {F : Type} [Field F] (σ : ℕ → F) (s : ℕ → Term55) (p : Expr68) :
    term σ (p.term s) = p.read (fun j => term σ (s j)) := by
  induction p with
  | lit | atom => rfl
  | neg _ z => exact congrArg Neg.neg z
  | add _ _ s t => exact congrArg₂ (·+·) s t
  | mul _ _ s t => exact congrArg₂ (·*·) s t
  | pow _ n z => exact congrArg (fun v => v^n) z

theorem verify (co : ConstantsIn O) {φ : ℕ → K} {ρ : ℕ → ResidueField O}
    (at0 : ∀ j, Reduces O (φ j) ((project j).read ρ)) {p q : Expr68}
    (zero : p.read φ=0) (ok : test p q=true) :
    q.read ρ=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let σ : ℕ → ResidueField O := fun j => if j<4 then 1 else ρ (j-4)
  have nz : PackT.basis σ≠0 := mul_ne_zero one_ne_zero one_ne_zero
  have m : (fun j => term σ (base j))=ρ := by
    funext j
    change σ (j+4)=_
    simp [σ]
  have n : (fun j => term σ (completed j))=fun j => (project j).read ρ := by
    funext j
    rw [completed,expr2,m]
  have c := (term_spec σ nz (p.term completed)).plus (term_spec σ nz (q.term base)).neg
  have z := add_neg_eq_zero.mp (PackT.zero_spec c nz ok)
  rw [expr2,expr2,n,m] at z
  have w := reduce co φ ρ at0 p
  rw [z,zero] at w
  exact w.unique (Reduces.zero O)

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
