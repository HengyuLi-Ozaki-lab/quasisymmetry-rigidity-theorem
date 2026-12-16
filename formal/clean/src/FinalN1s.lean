import ReadN1s
import GainN1s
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

def CutN1s (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  measuredN1s h r e/e^2∈O

def GainsN1s (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  Reduces O (bendN1q h e/e) 0 ∧ bendN1q h e/e^2∈O ∧
    corrN1q h e/e^2∈O ∧ δ (V76 h)/e∈O

theorem gainsN1s (r : Remaining) (rows : FieldRows h r)
    {R : ResidueField O} (g : MovingW0j h O (X h)⁻¹ R) (ok : X h/k h∈O)
    (cut : CutN1s h r O) : GainsN1s h O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨mv,eq,_⟩ := boundedN1p r rows g ok
  subst R
  let e := (X h)⁻¹
  let b := bendN1q h e
  let x := corrN1q h e
  obtain ⟨prev,defect,_⟩ := fixedW0p r rows g ok
  obtain ⟨be,xe,ze,db,rel⟩ := prev.1
  have ne : e≠0 := g.ne
  obtain ⟨i,rb⟩ : ∃ i, Reduces O (b/e) i := ⟨_,Reduces.self (⟨_,be⟩:O)⟩
  obtain ⟨j,rx⟩ : ∃ j, Reduces O (x/e) j := ⟨_,Reduces.self (⟨_,xe⟩:O)⟩
  have z : Reduces O (measuredN1s h r e/e) 0 := by
    change measuredN1s h r e/e^2∈O at cut
    have sm := smulW1f g.te cut
    rw [show (X h)⁻¹=e from rfl] at sm
    convert sm using 1
    field_simp <;> ring
  have zi := (mul_eq_zero.mp ((readN1s r g rb rx (rel _ _ rb rx)).unique z)).resolve_left
    (by norm_num : (-240:ResidueField O)≠0)
  subst i
  have mb : b∈intrinsic h := add_mem (mul_mem (pow_mem g.me 2) (pow_mem (intrinsic_jets h 0).1 2))
    (natCast_mem (intrinsic h) 4)
  have gb := gainN1s g mb rb db
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have inv := (Reduces.one O).div eight (by norm_num)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using g.co.specialize (3:ℂ)
  refine ⟨rb,gb,?_,?_⟩
  · change (b+8*x)/e^2∈O at ze
    change b/e^2∈O at gb
    change x/e^2∈O
    convert O.toSubring.mul_mem (as_member inv) (O.toSubring.sub_mem ze gb) using 1
    ring
  · change (8*δ (V76 h)-3*(b/e)*V76 h)/e∈O at defect
    change b/e^2∈O at gb
    change δ (V76 h)/e∈O
    convert O.toSubring.mul_mem (as_member inv) (O.toSubring.add_mem defect
      (O.toSubring.mul_mem (O.toSubring.mul_mem (as_member three) gb) mv)) using 1
    ring

end QSR.Integration.Ord.AxisField.Lower
