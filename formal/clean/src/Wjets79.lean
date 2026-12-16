import Assembly77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem wrates79 (g : Tangent69 h O η) {w s p q l : ResidueField O}
    (hw : Reduces O (W h) w) (mw : δ (W h) ∈ O)
    (hs : Reduces O (S74 h) s) (ds : Reduces O (η*δ (S74 h)) p)
    (hp : Reduces O (η*δ (δ (W h))) p)
    (hq : Reduces O (η^2*δ (δ (δ (W h)))) q)
    (hl : Reduces O (δ η) l) :
    Pair74 h O η 1 w 0 ∧ Pair74 h O η 1 s p ∧ Pair74 h O η 1 p (q+l*p) := by
  have le : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have m₀ := le (first_coords h).2.1
  have m₂ := intrinsic_stable h _ (intrinsic_stable h _ m₀)
  have dw := g.tiny.mul (Reduces.self (⟨_,mw⟩ : O))
  rw [zero_mul] at dw
  refine ⟨⟨_,m₀,by rw [one_mul];exact hw,by rw [one_mul];exact dw⟩,
    ⟨_,(mem74 h).1,by rw [one_mul];exact hs,by rw [one_mul];exact ds⟩,
    ⟨_,mul_mem g.inside m₂,by rw [one_mul];exact hp,?_⟩⟩
  rw [one_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  convert hq.add (hl.mul hp) using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
