import ProfileW0r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EndW0r


theorem needed (g : MovingW0j h O (X h)⁻¹ 1)
    (iv : V76 h∈O) {d : ResidueField O} (md : Reduces O (X h/k h) d) (sq : d^2= -(1/4))
    (gains : GainsN1s h O) {w : ResidueField O} (hw : Reduces O (W h) w)
    (head : 2*w^2 + putConstant g.co ((m.a:ℂ)*(m.b:ℂ))=0) :
    let e := (X h)⁻¹
    w ≠ 0 ∧ Reduces O (e^2*k h^2) (-4) ∧ Reduces O (δ (e^2*k h^2)) 0 ∧
    Reduces O (corrN1q h e/e) 0 ∧ Reduces O (δ (W h)) (w^2) ∧
    Reduces O (e*δ (δ (W h))) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nw : w ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0),mul_zero,zero_add] at head
    apply (m.laws.elliptic.ne' : m.a*m.b ≠ 0)
    apply Complex.ofReal_injective
    apply (putConstant g.co).injective
    rwa [Complex.ofReal_mul,Complex.ofReal_zero,map_zero]
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using g.co.specialize (4:ℂ)
  obtain ⟨sb,_,mb,_⟩ := smallN1q g md sq
  have rc := sb.sub four
  rw [bendN1q,add_sub_cancel_right,zero_sub] at rc
  have dc := scaledN1q g g.me g.ne (ratesN1q g).1 mb gains.1
  have d4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  rw [mul_div_cancel_left₀ _ g.ne,mul_zero,bendN1q,map_add,d4,add_zero] at dc
  have rx : Reduces O (corrN1q h (X h)⁻¹/(X h)⁻¹) 0 := by
    have ne := g.ne
    let e := (X h)⁻¹
    have r2 : corrN1q h e/e^2∈O := gains.2.2.1
    have s := smulW1f g.te r2
    rw [show (X h)⁻¹=e from rfl] at s ne ⊢
    convert s using 1
    field_simp <;> ring
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have zs := smulW1f (by simpa using g.st.pow 2 : Reduces O ((k h)⁻¹^2) 0) iv
  rw [V76,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at zs
  have cp := g.co.specialize ((m.a:ℂ)*(m.b:ℂ))
  rw [map_mul] at cp
  have rw' := zs.sub (cp.add (hw.pow 2))
  rw [S74,q68,add_sub_cancel_left] at rw'
  have dw : Reduces O (δ (W h)) (w^2) := by
    convert rw' using 1
    linear_combination head
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact ⟨nw,rc,dc,rx,dw,g.still _ (intrinsic_stable h _ (l (first_coords h).2.1)) (as_member dw)⟩


end EndW0r
end QSR.Integration.Ord.AxisField.Lower
