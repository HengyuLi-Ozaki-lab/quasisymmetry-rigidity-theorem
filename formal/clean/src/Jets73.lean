import Coords73
import Rates73
import Edge70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) (4*x^2-6*x*y+8*y^2))
    (he : Reduces O (η^2 * δ (y68 h)) (2*x*y-2*y^2))

include co st g hw hu hx hy hd he in
theorem jets73 :
    let k₀ := k h
    let s := -2*v
    Reduces O (η * (k₀⁻¹ * δ^[1] k₀)) x ∧
    Reduces O (η^2 * (k₀⁻¹ * δ^[2] k₀)) (K2_73 x y) ∧
    Reduces O (η^3 * (k₀⁻¹ * δ^[3] k₀)) (K3_73 x y) ∧
    Reduces O (η^4 * (k₀⁻¹ * δ^[4] k₀)) (K4_73 x y) ∧
    Reduces O (q68 h + W h^2 + δ (W h)) s ∧
    Reduces O (η * δ (δ (W h))) (s*(y-2*x)) ∧
    Reduces O (η^2 * δ (δ (δ (W h)))) (s*W3_73 x y) ∧
    Reduces O (η^3 * δ (δ (δ (δ (W h))))) (s*W4_73 x y) := by
  obtain ⟨a,b⟩ := xy73 h hx hy hd he
  let c := sRate73 h co hu hx hy hd he
  obtain ⟨_,_,_,m⟩ := xy70 h g
  obtain ⟨k1,k2,_⟩ := k70 h co hx hd (Reduces.self (⟨_,m⟩ : O))
  have k2' : Reduces O (η^2*((k h)⁻¹ * δ^[2] (k h))) (K2_73 x y) := by
    unfold K2_73
    convert k2 using 1
    ring
  have k3 := kSucc73 h g hx (k2rate73 h a b) k2'
  rw [sub_add_cancel] at k3
  have k4 := kSucc73 h g hx (k3rate73 h a b) k3
  rw [sub_add_cancel] at k4
  obtain ⟨s,p,q⟩ := w70 h co st g hw hu hx hy hd he
  have q' : Reduces O (η^2*δ (δ (δ (W h)))) ((-2*v)*W3_73 x y) := by
    unfold W3_73
    convert q using 1
    ring
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have m₀ := (intrinsic_stable h)
  have next := (w3rate73 h a b c).next g
    (m₀ _ (m₀ _ (m₀ _ (l (first_coords h).2.1)))) q'
  exact ⟨k1,k2',k3,k4,s,by convert p using 1;ring,q',next⟩

end QSR.Integration.Ord.AxisField.Lower
