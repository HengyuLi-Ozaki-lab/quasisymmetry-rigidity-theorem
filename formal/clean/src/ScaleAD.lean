import SpecAD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


variable [CharZero F] {s z w c x y : F} {a u C : ResidueField V}

theorem Center.drive (g : Center V D s z w c a u C) (rows : Rows D z w c x y) :
    ∃ A : ResidueField V, Reduces V (s*(x-y)) A ∧ PosIW1i (2*A) := by
  letI : CharZero (ResidueField V) := g.co.characteristic
  obtain ⟨d,rd⟩ := datum _ (g.log z)
  have nz := g.nz
  have p := g.strict _ nz g.small _ rd
  refine ⟨d/2,?_,by rwa [mul_div_cancel₀ _ (by norm_num : (2:ResidueField V)≠0)]⟩
  have q := rd.div (numV V 2) (by norm_num)
  simp only [Nat.cast_ofNat] at q
  rw [rows.1] at q
  convert q using 1
  field_simp
  <;> ring

theorem Center.first (g : Center V D s z w c a u C) (rows : Rows D z w c x y)
    {v : F} {A b G E f : ResidueField V} (rv : Reduces V v b)
    (rA : Reduces V (s*(x-y)) A) (rG : Reduces V (v*(s*y)) G)
    (rE : Reduces V (v*(s^2*D x)) E) (rF : Reduces V (v*(s^2*D y)) f) :
    b*(C-2*u^2+2*u*A)+(12*u-8*A)*G+4*f=0 ∧
    Reduces V (9*(v*(s*y))*(z*(s*y))) (-(b*(-4*C-6*u^2-4*u*A)+(2*u+16*A)*G-8*f)) := by
  obtain ⟨_,P,Q,T,R,H,_,prop⟩ := rows
  have rz := g.small
  have rC := g.param
  have rU := g.shear
  obtain ⟨p,rP⟩ := datum _ ((prop V g.co (as_member rz)).2.1 _ g.mem (as_member rU))
  have hR := ((((rz.mul ((rE.add (((numV V 3).mul rU).mul ((rv.mul rA).add rG))).add (rv.mul rP))).add (rv.mul ((rC.sub ((numV V 2).mul (rU.pow 2))).add (((numV V 2).mul rU).mul rA)))).add ((((numV V 12).mul rU).sub ((numV V 8).mul rA)).mul rG)).add ((numV V 4).mul rF))
  have hH := (((((rz.mul (((((numV V 2).mul rE).sub rF).add (rv.mul (((((numV V 2).mul rC).add ((numV V 6).mul (rU.pow 2))).sub (((numV V 12).mul rU).mul rA)).add ((numV V 8).mul (rA.pow 2))))).add (((((numV V 13).neg).mul rU).add ((numV V 18).mul rA)).mul rG))).add (rv.mul (((((numV V 4).neg).mul rC).sub ((numV V 6).mul (rU.pow 2))).sub (((numV V 4).mul rU).mul rA)))).add ((((numV V 2).mul rU).add ((numV V 16).mul rA)).mul rG)).sub ((numV V 8).mul rF)).neg)
  simp only [Nat.cast_ofNat,zero_mul,zero_add] at hR hH
  constructor
  · apply hR.unique
    convert Reduces.zero V using 1
    linear_combination v*s^2*R
  · convert hH using 1
    linear_combination v*s^2*H

theorem Center.last (g : Center V D s z w c a u C) (rows : Rows D z w c x y)
    (sm : Reduces V (z^2*w) 0)
    {b : F} {W G X Y d f : ResidueField V} (mb : b∈V)
    (rU : Reduces V (b*w) W) (rC : Reduces V (b^2*c) G)
    (rX : Reduces V (b*x) X) (rY : Reduces V (b*y) Y)
    (rE : Reduces V (b^2*D x) d) (rF : Reduces V (b^2*D y) f) :
    8*d+2*G-64*Y^2+30*W*Y+48*X*Y-23*W^2+44*W*X-32*X^2=0 := by
  obtain ⟨_,P,Q,T,_,_,J,prop⟩ := rows
  obtain ⟨mt,_,q⟩ := prop V g.co (as_member g.small)
  have l := smallMul g.small (q _ mb (as_member rU) (as_member rX) (as_member rY)
    (as_member rE) (as_member rF))
  have h := smallMul sm (V.toSubring.mul_mem (V.pow_mem (as_member rU) 2) mt)
  have p := (((((((((numV V 8).mul rE).add ((numV V 2).mul rC)).sub ((numV V 64).mul (rY.pow 2))).add (((numV V 30).mul rU).mul rY)).add (((numV V 48).mul rX).mul rY)).sub ((numV V 23).mul (rU.pow 2))).add (((numV V 44).mul rU).mul rX)).sub ((numV V 32).mul (rX.pow 2)))
  simp only [Nat.cast_ofNat] at p
  apply p.unique
  have t := (l.add h).neg
  rw [zero_add,neg_zero] at t
  convert t using 1
  linear_combination b^2*J

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
