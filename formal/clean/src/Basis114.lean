import List114
import Rate114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem basis114 (co : ConstantsIn O) {v b w : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b) (nb : b ≠ 0) :
    Slow114 h O (read55 h r W74) ∧ Slow114 h O (((k h)^2)⁻¹) := by
  let A := (k h)⁻¹^2
  rw [(readS74 h r).2.2.1,← inv_pow]
  have mA : A ∈ intrinsic h :=
    pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 2
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have mw : W h ∈ intrinsic h := low (first_coords h).2.1
  have dw : δ (W h) ∈ O := by
    have jm := slots81 h r co st tan hw hu nx hb nb 23 (by decide)
    change (k h)⁻¹^0 * η^0 * δ^[1] (j h) ∈ O at jm
    rw [pow_zero,pow_zero,one_mul,one_mul] at jm
    change δ^[1] (W h) ∈ O
    rw [← scaled_rates68]
    exact O.mul_mem _ _ (co _) jm
  have dA : δ A = -2*X h*A := by
    unfold A X
    rw [Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,div_eq_mul_inv]
    ring
  refine ⟨⟨mw,as_member hw,dw⟩,⟨mA,as_member (st.pow 2),?_⟩⟩
  have rx := hb.inv nb
  rw [inv_div,div_inv_eq_mul] at rx
  rw [dA,mul_assoc,mul_comm (X h)]
  exact O.mul_mem _ _ (neg_mem (natCast_mem O.toSubring 2)) (as_member rx)


end QSR.Integration.Ord.AxisField.Lower

