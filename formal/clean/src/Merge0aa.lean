import Labels0aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {σ : ℕ → K}

noncomputable def level (p : PackT.Data) : Bool := p.ok && decide (p.p.height  ≤  3+p.d)

theorem transfer (g : Scaled O e σ) (sm : Reduces O e 0)
    {v : K} {p : PackT.Data} (a : PackT.Correct σ v p)
    (l : level p = true) : Reduces O (e^4*v) 0 := by
  obtain ⟨ok,le⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨ns,_,eq⟩ := a ok
  have f := g.raw p.p (3+p.d) (of_decide_eq_true le)
  rw [eq] at f
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  have he := left_ne_zero_of_mul g.nz
  have hb := right_ne_zero_of_mul g.nz
  convert smulW1f sm (O.toSubring.mul_mem (O.toSubring.mul_mem f (O.pow_mem g.units p.d)) inv) using 1
  rw [pow_add,mul_inv_rev,mul_pow,inv_pow,inv_pow]
  field_simp
  ring

noncomputable def remap (ρ : ℕ → Term55) : Term55 → Term55 :=
  @Term55.rec (fun _ => Term55) ρ .lit (fun _ _ => .add) (fun _ _ => .mul) (fun _ => .neg)
    (fun _ => .inv) (fun _ => .der) (fun _ _ => .sub) (fun _ _ => .div) (fun _ n a => .pow a n)

theorem remap_pval (σ : ℕ → K) (ρ : ℕ → Term55) (p : Term55) :
    pval σ (remap ρ p) = pval (fun i => pval σ (ρ i)) p := by
  induction p with
  | atom | lit | der => rfl
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | mul _ _ a b => exact congrArg₂ (·*·) a b
  | sub _ _ a b => exact congrArg₂ (·-·) a b
  | div _ _ a b => exact congrArg₂ (·/·) a b
  | neg _ a => exact congrArg Neg.neg a
  | inv _ a => exact congrArg Inv.inv a
  | pow _ n a => exact congrArg (·^n) a

noncomputable def plain (i : ℕ) : Term55 :=
  if i=0 then .pow (.atom 0) 2 else
  if (2 ≤ i ∧ i ≤ 15) ∨ (41 ≤ i ∧ i ≤ 46) ∨ (52 ≤ i ∧ i ≤ 55) then .atom i else .lit 0

noncomputable def refined (i : ℕ) : Term55 :=
  let x := Term55.atom 0
  if i=0 then .sub (.atom 1) (.mul (.lit 4) (.pow x 2)) else
  if i=42 then x else
  if i=43 then .add (.atom 16) (.pow x 2) else
  if i=44 then .add (.mul (.atom 29) x) (.mul (.lit 2) (.pow x 3)) else
  if i=45 then .add (.mul (.atom 30) (.pow x 2)) (.mul (.lit 6) (.pow x 4)) else
  if i=46 then .add (.mul (.atom 31) (.pow x 3)) (.mul (.lit 24) (.pow x 5)) else
  if i=53 then .div (.atom 32) x else
  if i=54 then .atom 33 else
  if i=55 then .mul (.atom 36) x else
  if (2 ≤ i ∧ i ≤ 15) ∨ i=41 ∨ i=52 then .atom i else .lit 0

end QSR.Integration.Ord.AxisField.Lower.Strong0aa
