import EndsW0o
import ClockW0p
import CurveW0p
import DefectW0p
import ObserveW0p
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

noncomputable def RegularW0p (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  RegularW0o h O ∧
  (8*δ (V76 h)-3*(bendN1q h e/e)*V76 h)/e∈O ∧ δ (δ (V76 h))∈O

theorem fixedW0p (r : Remaining) (rows : FieldRows h r)
    {R : ResidueField O} (g : MovingW0j h O (X h)⁻¹ R) (ok : X h/k h∈O) :
    RegularW0p h O := by
  let e := (X h)⁻¹
  let b := bendN1q h e/e
  let x := corrN1q h e/e
  let y := (e^3*δ (δ (X h))-2)/e
  let z := (e^4*δ (δ (δ (X h)))-6)/e
  obtain ⟨iv,eq,d,md,sd⟩ := boundedN1p r rows g ok
  subst R
  have prev := fixedW0o r rows g ok
  have ip := prev.2.2.1
  obtain ⟨ib,ix,isum⟩ := regularN1q r rows g ok
  obtain ⟨_,_,mB,mX⟩ := smallN1q g md sd
  have me : e∈intrinsic h := g.me
  have mb : b∈intrinsic h := div_mem mB me
  have mx : x∈intrinsic h := div_mem mX me
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mf := intrinsic_stable h _ (intrinsic_stable h _ (lo (first_coords h).2.2.2))
  have my : y∈intrinsic h := div_mem (sub_mem (mul_mem (pow_mem me 3) mf)
    (natCast_mem (intrinsic h) 2)) me
  have mz : z∈intrinsic h := div_mem (sub_mem (mul_mem (pow_mem me 4) (intrinsic_stable h _ mf))
    (natCast_mem (intrinsic h) 6)) me
  have ms : 3*b+2*y+z∈intrinsic h := add_mem
    (add_mem (mul_mem (natCast_mem (intrinsic h) 3) mb) (mul_mem (natCast_mem (intrinsic h) 2) my)) mz
  have rb := Reduces.self (⟨_,ib⟩:O)
  have rx := Reduces.self (⟨_,ix⟩:O)
  have rv := Reduces.self (⟨_,iv⟩:O)
  obtain ⟨ry,rz⟩ := xjetsW0o g rx
  have iS : 3*b+2*y+z∈O := O.toSubring.add_mem (O.toSubring.add_mem
    (O.toSubring.mul_mem (natCast_mem O.toSubring 3) ib)
    (O.toSubring.mul_mem (natCast_mem O.toSubring 2) (as_member ry))) (as_member rz)
  have reg : (b+8*x)/e∈O := by
    convert isum using 1
    unfold b x e
    ring
  obtain ⟨db,fy,fz⟩ := clockW0p g
  obtain ⟨ds,rel⟩ := curveW0p g ib ix (as_member ry) mb mx my mz reg db fy fz
  exact ⟨prev,defectW0p g (intrinsic_stable h _ vmemW1i) ms vmemW1i iS iv ip ds rel
    (observeW0p r rows g ok ip rb rx rv)⟩

end QSR.Integration.Ord.AxisField.Lower
