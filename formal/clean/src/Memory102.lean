import Assembly100

/-! All representatives of the moving clock and the P quotient belong to
the same intrinsic subfield, before applying any residue map. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem memory102 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ} {v b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*realInclusion m.a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
    ρ ∈ intrinsic h ∧ E ∈ intrinsic h ∧ T ∈ intrinsic h ∧ V ∈ intrinsic h ∧
      U ∈ intrinsic h ∧ G ∈ intrinsic h := by
  intro Z J ρ E T V U G
  obtain ⟨_,_,_,_,_,_,_,mZ,mJ,_⟩ := chart
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have ma : realInclusion m.a ∈ intrinsic h := (intrinsic h).algebraMap_mem (m.a:ℂ)
  have two : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have z₁ := intrinsic_stable h _ mZ
  have j₁ := intrinsic_stable h _ mJ
  have mρ : ρ ∈ intrinsic h := div_mem mZ z₁
  exact ⟨mρ, div_mem (mul_mem mρ mZ) (mul_mem two ma), div_mem (mul_mem mρ j₁) mJ,
    div_mem (mul_mem (pow_mem mρ 2) (intrinsic_stable h _ z₁)) mZ,
    div_mem (mul_mem (pow_mem mρ 2) (intrinsic_stable h _ j₁)) mJ,
    div_mem (mul_mem ma mρ) (mul_mem (mul_mem two (pow_mem (inv_mem mk) 2)) mJ)⟩

theorem pmem102 (h : Ready u m) {T V U G E : K}
    (mT : T ∈ intrinsic h) (mV : V ∈ intrinsic h) (mU : U ∈ intrinsic h)
    (mG : G ∈ intrinsic h) (mE : E ∈ intrinsic h) :
    (V+2*T+U+G)/E ∈ intrinsic h :=
  div_mem (add_mem (add_mem (add_mem mV (mul_mem (natCast_mem _ 2) mT)) mU) mG) mE

end QSR.Integration.Ord.AxisField.Lower
