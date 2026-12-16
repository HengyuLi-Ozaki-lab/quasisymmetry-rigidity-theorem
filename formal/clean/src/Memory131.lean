import Slots131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6600000
set_option maxRecDepth 18000

private theorem allSlots131 {P : K → Prop}
    {I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l : K}
    (hI : P I) (hg : P g) (ha : P a) (hb : P b) (hlam : P lam)
    (h₅ : P p₅) (h₆ : P p₆) (h₇ : P p₇) (h₈ : P p₈)
    (hA : P A) (hd : P d) (hw : P w) (hx : P x) (hz : P z)
    (hv : P v) (hu : P u) (hf : P f) (hl : P l) (h0 : P 0) :
    ∀ j, P (slots131 I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l j) := by
  intro j
  unfold slots131
  have step {x y : K} {e : Prop} [Decidable e] (hx : P x) (hy : P y) :
      P (if e then x else y) := by split <;> assumption
  exact step hI (step hg (step ha (step hb (step hlam (step h₅ (step h₆ (step h₇ (step h₈ 
    (step hA (step hd (step hw (step hx (step hz (step hv (step hu (step hf (step hl h0)))))))))))))))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- The same chart supplies all representatives, including the inverse unit
used for the change of coordinates. -/
theorem memory131 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    (∀ j, σ j ∈ intrinsic h) ∧
      (A ∈ O → W h ∈ O → G ∈ O → T/G ∈ O → E/G^2 ∈ O → V/G ∈ O → U/G ∈ O →
        F/G ∈ O → L/G ∈ O → ∀ j, σ j ∈ O) := by
  intro a A Z J ρ E T V U F L₀ G σ
  obtain ⟨mρ,mE,mT,mV,mU,mG⟩ := memory102 h r chart
  obtain ⟨_,_,_,md,_,_,rd⟩ := chart130 h r chart
  obtain ⟨_,_,_,_,_,_,_,mZ,mJ,_⟩ := chart
  have mA : A ∈ intrinsic h := pow_mem (inv_mem (show k h ∈ intrinsic h from
    (intrinsic_jets h 0).1)) 2
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have mw : W h ∈ intrinsic h := low (first_coords h).2.1
  have mF : F ∈ intrinsic h :=
    div_mem (mul_mem (pow_mem mρ 3)
      (intrinsic_stable h _ (intrinsic_stable h _ (intrinsic_stable h _ mZ)))) mZ
  have mL : L₀ ∈ intrinsic h :=
    div_mem (mul_mem (pow_mem mρ 3)
      (intrinsic_stable h _ (intrinsic_stable h _ (intrinsic_stable h _ mJ)))) mJ
  constructor
  · have mc : ∀ c : ℝ, realInclusion c ∈ intrinsic h :=
      fun c => (intrinsic h).algebraMap_mem (c:ℂ)
    exact allSlots131 (P := fun x => x ∈ intrinsic h) ((intrinsic h).algebraMap_mem i)
      mG (mc m.a) (mc m.b) (mc m.lam) (mc r.K₀) (mc (r.p₂ 0)) (mc (r.p₂ 1)) (mc (r.p₂ 2))
      mA md mw (div_mem mT mG) (div_mem mE (pow_mem mG 2)) (div_mem mV mG) (div_mem mU mG)
      (div_mem mF mG) (div_mem mL mG) (zero_mem _)
  · intro hA hw hg ht hz hv hu hf hl
    have oc : ∀ c : ℝ, realInclusion c ∈ O := fun c => co (c:ℂ)
    exact allSlots131 (P := fun x => x ∈ O) (co i) hg (oc m.a) (oc m.b) (oc m.lam)
      (oc r.K₀) (oc (r.p₂ 0)) (oc (r.p₂ 1)) (oc (r.p₂ 2)) hA (as_member rd) hw ht hz hv hu
      hf hl O.zero_mem

end QSR.Integration.Ord.AxisField.Lower
