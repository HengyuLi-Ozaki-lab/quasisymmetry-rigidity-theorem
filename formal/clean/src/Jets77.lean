import Limit75
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

/-- The leading derivatives of S and W are evaluated at the same place.
The last two coordinates require only the logarithmic derivative bound. -/
theorem jets77 {w v y : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hy : Reduces O (η*δ (U h)) y) :
    ∃ q r : ResidueField O, Reduces O (S74 h) (-2*v) ∧
      Reduces O (η*δ (S74 h)) (-2*y) ∧ Reduces O (η*δ (δ (W h))) (-2*y) ∧
      Reduces O (η^2*δ (δ (δ (W h)))) q ∧ Reduces O (η^3*δ (δ (δ (δ (W h))))) r := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have er : error68 h = S74 h + 2*U h := by unfold error68 S74; ring
  have z0 : Reduces O (error68 h) 0 := by
    simpa only [pow_zero,one_mul,Function.iterate_zero_apply] using error70 h co st g 0
  have z1 : Reduces O (η*δ (error68 h)) 0 := by
    simpa only [pow_one] using error70 h co st g 1
  rw [er] at z0 z1
  have hs : Reduces O (S74 h) (-2*v) := by
    convert z0.sub (two.mul hu) using 1 <;> ring
  have hs' : Reduces O (η*δ (S74 h)) (-2*y) := by
    rw [Derivation.map_add,Derivation.leibniz,derivative_numeral δ 2,
        smul_zero,add_zero,smul_eq_mul] at z1
    convert z1.sub (two.mul hy) using 1 <;> ring
  have cq : Reduces O (q68 h) _ :=
    (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have dw := hs.sub (cq.add (hw.pow 2))
  rw [S74,add_sub_cancel_left] at dw
  have w1 := g.tiny.mul dw
  rw [zero_mul] at w1
  have w2 : Reduces O (η*δ (δ (W h))) (-2*y) := by
    have dq : δ (q68 h) = 0 := by
      simp only [q68,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,zero_add]
    have d := (two.mul hw).mul w1
    rw [mul_zero] at d
    rw [S74,Derivation.map_add,Derivation.map_add,dq,zero_add,pow_two,Derivation.leibniz,smul_eq_mul] at hs'
    convert hs'.sub d using 1 <;> ring
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have md := intrinsic_stable h _ (l (first_coords h).2.1)
  have integral (i : ℕ) : η^i*δ^[i] (δ (W h)) ∈ O := by
    simpa only [one_mul] using mult_jet70 h g md (t:=1) (by rw [one_mul]; exact as_member dw) i
  exact ⟨_,_,hs,hs',w2,Reduces.self (⟨_,integral 2⟩ : O),Reduces.self (⟨_,integral 3⟩ : O)⟩

end QSR.Integration.Ord.AxisField.Lower

