import NormBE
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

noncomputable def nilF : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun i => decide (i=0)) (fun _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false)

noncomputable def sumF (a b : Form65) := if nilF a then b else if nilF b then a else .add a b
noncomputable def mulF (a b : Form65) := if nilF a then Form65.lit 0 else if nilF b then .lit 0 else .mul a b

structure Jet where
  base : Form65
  slope : Form65
  const : Form65
  rate : Form65
  last : Form65

noncomputable def flatJet (p : Form65) : Jet := ⟨p,.lit 0,p,.lit 0,.lit 0⟩
noncomputable def slot (j : ℕ) : Jet :=
  if j=9 ∨ j=11 ∨ j=12 then ⟨.lit 0,.lit 0,.lit 0,.lit 0,.atom j⟩ else
  if j=13 then ⟨.lit 0,.lit 1,.lit 0,.lit 1,.lit 0⟩ else
  if j=10 then ⟨.atom j,.lit 0,.lit 0,.lit 0,.lit 0⟩ else flatJet (.atom j)

noncomputable def Jet.add (a b : Jet) : Jet :=
  ⟨sumF a.base b.base,sumF a.slope b.slope,sumF a.const b.const,
   sumF a.rate b.rate,sumF a.last b.last⟩

noncomputable def Jet.mul (a b : Jet) : Jet :=
  ⟨mulF a.base b.base,sumF (mulF a.slope b.base) (mulF a.base b.slope),
   mulF a.const b.const,sumF (mulF a.rate b.const) (mulF a.const b.rate),
   sumF (sumF (mulF a.last b.const) (mulF a.const b.last))
      (mulF (.atom 13) (mulF a.rate b.rate))⟩

noncomputable def jet : Form65 → Jet :=
  @Form65.rec (fun _ => Jet) (fun i => flatJet (.lit i)) slot
    (fun _ _ a b => a.add b) (fun _ _ a b => a.mul b)

noncomputable def proved (p r : Form65) :=
  identityCheck (jet p).base && identityCheck (jet p).slope &&
    identityCheck (subHW1j (jet p).last r)

theorem evalNilF (a : Form65) (e : nilF a=true) : a.eval σ=0 := by
  cases a with
  | lit i =>
    change decide (i=0)=true at e
    rw [lit_evalHW1j,of_decide_eq_true e,Int.cast_zero]
  | _ => exact False.elim (Bool.false_ne_true e)

theorem evalSumF (σ : ℕ → K) (a b : Form65) :
    (sumF a b).eval σ=a.eval σ+b.eval σ := by
  unfold sumF
  split
  · next h => rw [evalNilF _ h,zero_add]
  · split
    · next h => rw [evalNilF _ h,add_zero]
    · rfl

theorem evalMulF (σ : ℕ → K) (a b : Form65) :
    (mulF a b).eval σ=a.eval σ*b.eval σ := by
  unfold mulF
  split
  · next h => rw [evalNilF _ h,zero_mul,lit_evalHW1j,Int.cast_zero]
  · split
    · next h => rw [evalNilF _ h,mul_zero,lit_evalHW1j,Int.cast_zero]
    · rfl

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
