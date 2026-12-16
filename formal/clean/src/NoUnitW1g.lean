import AssemblyW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
variable {η : K}

def SlopesW1g (O : ValuationSubring K) (η : K) : Prop :=
  ∀ z ∈ intrinsic h, z ≠ 0 → z ∈ O → ∀ y : ResidueField O,
    Reduces O (η*δ z/z) y → ∃ n j : ℕ, n ≠ 0 ∧ (n:ResidueField O)*y = -j

theorem noUnitW1g (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) {w v : ResidueField O} (hw : Reduces O (W h) w)
    (nw : w ≠ 0) (hu : Reduces O (U h) v) (nv : v≠0)
    (g : Tangent69 h O η) (all : Still75 h O η) (p : η * X h = 1)
    (sl : SlopesW1g h O η) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have du := all _ (ll (first_coords h).2.2.1) (as_member hu)
  have bounded : η / (k h)⁻¹^2 ∈ O := by
    by_contra pole
    obtain ⟨z,one,_,t⟩ := pole_inverse pole
    have i := eq_inv_of_mul_eq_one_left one
    rw [inv_div] at i
    have sm : Reduces O ((k h)⁻¹^2/η) 0 := ⟨z,i,t⟩
    have slow := system72 h r rows co st g hw hu nv sm
    have y0 := (narrow73 h r rows co st g hw hu nw nv slow sm).2.1
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have y2 : Reduces O (η*y68 h) 2 := by
      rw [y68,mul_add,← mul_div_assoc,mul_left_comm η 2,p,mul_one,div_eq_mul_inv]
      simpa only [zero_mul,zero_add] using (du.mul (hu.inv nv)).add two
    exact two_ne_zero (y2.unique y0)
  let b := residue O (⟨_,bounded⟩:O)
  have hb : Reduces O (η / (k h)⁻¹^2) b := Reduces.self (⟨_,bounded⟩:O)
  have nb : b≠0 := by
    intro e
    rw [e] at hb
    have q := (vertical71 h r rows co st g hw hu hb).1
    rw [p] at q
    exact zero_ne_one (q.unique (Reduces.one O))
  obtain ⟨d,q⟩ := null75 h r rows co st g hw hu nv hb nb all p du
  exact exclude76 h r rows co st hw hu g hb ⟨nb,p,all,d,q,sl⟩

end QSR.Integration.Ord.AxisField.Lower
