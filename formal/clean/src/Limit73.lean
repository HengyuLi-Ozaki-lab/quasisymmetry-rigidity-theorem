import Both73
import Slow72
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Narrow73 (O : ValuationSubring K) (η : K) :=
  Reduces O ((k h)⁻¹^4 / η^3) 0 ∧ Reduces O (η*y68 h) 0 ∧
    ∃ x : ResidueField O, x ≠ 0 ∧ Reduces O (η*X h) x ∧ Reduces O (η^2*δ (X h)) (4*x^2)

theorem narrow73 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w v : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nw : w ≠ 0) (nv : v ≠ 0) (slow : Slow72 h O η)
    (sm : Reduces O ((k h)⁻¹^2/η) 0) : Narrow73 h O η := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨x,y,d,e,hx,hy,hd,he,nz,rfl,rfl⟩ := slow
  have kn : (k h)⁻¹^4 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have bad : η^3/((k h)⁻¹^4) ∉ O := by
    intro a
    have t : Reduces O ((k h)⁻¹^4 / (k h)⁻¹^4) 1 := by rw [div_self kn];exact Reduces.one O
    exact one_ne_zero (both73 h r co st g hw hu hx hy hd he rows sm
      (Reduces.self (⟨_,a⟩ : O)) t nz nv)
  obtain ⟨c,one,_,z⟩ := pole_inverse bad
  have i := eq_inv_of_mul_eq_one_left one
  rw [inv_div] at i
  have b : Reduces O ((k h)⁻¹^4 / η^3) 0 := ⟨c,i,z⟩
  have a : Reduces O (η^3/η^3) 1 := by rw [div_self (pow_ne_zero _ g.ne)];exact Reduces.one O
  have q := face73 h r co st g hw hu hx hy hd he rows sm a b
  dsimp only at q
  rw [one_mul,zero_mul,add_zero] at q
  have eq := (mul_eq_zero.mp q).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero (by norm_num) nv))) nw)
  subst y
  rw [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hd
  exact ⟨b,hy,x,nz.resolve_right (not_not.mpr rfl),hx,hd⟩

def Reduced73 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧
    (Reduces O ((k h)⁻¹^2 / η) 0 → Slow72 h O η ∧ Narrow73 h O η)

theorem measured_reduced73 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Reduced73 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,fast,slow⟩ := measured_ends72 h r rows f mf rank
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ ![w,v] := i
  have nonzero {z : ResidueField O} (tr : Transcendental ℂ z) : z ≠ 0 := by
    intro e
    rw [e] at tr
    exact tr isAlgebraic_zero
  refine ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,fast,fun sm =>
    ⟨slow sm,narrow73 h r rows co st g hw hu ?_ ?_ (slow sm) sm⟩⟩
  · exact nonzero (hi.transcendental 0)
  · exact nonzero (hi.transcendental 1)

end QSR.Integration.Ord.AxisField.Lower
