import FinalN1q
import ObserveW0o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

noncomputable def RegularW0o (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  RegularN1q h O ∧ V76 h∈O ∧ δ (V76 h)∈O ∧
  Reduces O (8*δ (V76 h)-3*(bendN1q h e/e)*V76 h) 0 ∧
  ∀ β ν : ResidueField O, Reduces O (bendN1q h e/e) β → Reduces O (V76 h) ν →
    Reduces O (δ (V76 h)) (3*β*ν/8)

theorem fixedW0o (r : Remaining) (rows : FieldRows h r)
    {R : ResidueField O} (g : MovingW0j h O (X h)⁻¹ R) (ok : X h/k h∈O) :
    RegularW0o h O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨mv,eq,_⟩ := boundedN1p r rows g ok
  subst R
  have reg := fixedN1q r rows g ok
  let e := (X h)⁻¹
  obtain ⟨be,xe,_,_,link⟩ := reg
  obtain ⟨ρ,rx⟩ : ∃ ρ, Reduces O (corrN1q h e/e) ρ := ⟨_,Reduces.self (⟨_,xe⟩:O)⟩
  have body (β ν : ResidueField O) (rb : Reduces O (bendN1q h e/e) β)
      (rv : Reduces O (V76 h) ν) : Reduces O (δ (V76 h)) (3*β*ν/8) := by
    convert observeW0o r rows g ok rb rx rv using 1
    rw [link _ _ rb rx]
    ring
  have rb := Reduces.self (⟨_,be⟩:O)
  have rv := Reduces.self (⟨_,mv⟩:O)
  have p := body _ _ rb rv
  refine ⟨fixedN1q r rows g ok,mv,as_member p,?_,body⟩
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using g.co.specialize (3:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  convert (eight.mul p).sub ((three.mul rb).mul rv) using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
