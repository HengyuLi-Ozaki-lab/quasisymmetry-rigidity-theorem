import BoundedAD
import CenterAD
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


variable [CharZero F] {s z w c x y : F} {a u C A : ResidueField V}

theorem Center.impossible (g : Center V D s z w c a u C)
    (rows : Rows D z w c x y) : False := by
  letI : CharZero (ResidueField V) := g.co.characteristic
  by_cases my : s*y∈V
  · exact g.bounded rows my
  obtain ⟨A,rA,pa⟩ := g.drive rows
  obtain ⟨v,one,_,sv'⟩ := pole_inverse my
  have sv : Reduces V (v:F) 0 := ⟨v,rfl,sv'⟩
  have ny : s*y≠0 := by intro e;rw [e] at my;exact my V.zero_mem
  have ns := g.ns
  have n := right_ne_zero_of_mul ny
  have iv := eq_inv_of_mul_eq_one_left one
  have rG : Reduces V (v*(s*y)) 1 := by rw [one];exact Reduces.one V
  obtain ⟨f,ly⟩ := datum _ (g.log y)
  have rF : Reduces V (v*(s^2*D y)) f := by
    rw [iv]
    convert ly using 1
    field_simp
    <;> ring
  have rE : Reduces V (v*(s^2*D x)) f := by
    have q := g.scaled rA g.rate
    have t := (sv.mul q).add rF
    rw [zero_mul,zero_add,map_sub] at t
    convert t using 1
    ring
  obtain ⟨p,q⟩ := g.first rows sv rA rG rE rF
  simp only [zero_mul,zero_add,mul_one,one] at p q
  have tiny : Reduces V (z^2*w) 0 := by
    have part (mw : w∈V) : Reduces V (z^2*w) 0 := by
      have t := g.small.pow 2
      rw [zero_pow (by decide : 2≠0)] at t
      exact smallMul t mw
    rcases g.cases with ⟨_,_,_,mw⟩|⟨_,_,_,mw⟩|⟨ha,hu,_⟩
    · exact part mw
    · exact part mw
    rw [hu] at p q
    have rs := q.div (numV V 9) (by norm_num)
    simp only [Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num : (9:F)≠0)] at rs
    have eq : -(2*(1:ResidueField V)+16*A-8*f)/9= -26/9 := by linear_combination 2*p/9
    rw [eq] at rs
    have ln : Reduces V (s*D s/s) 1 := by rw [mul_div_cancel_left₀ _ ns,←ha];exact g.rate
    have kz := sumLog g.toLogPlace g.nz ny (g.logZ rows rA)
      (sumLog g.toLogPlace ns n ln ly)
    have e := g.stationary rs (by norm_num) kz
    have t : 2*A=1 := by linear_combination e/2-p/8
    exact g.cubic rows rA ha hu (.inr t)
  have rU := sv.mul g.shear
  have rC := (sv.pow 2).mul g.param
  have rX := (sv.mul rA).add rG
  have e := sv.mul rE
  have h := sv.mul rF
  simp only [zero_pow (by decide : 2≠0),zero_mul,zero_add] at rU rC rX e h
  have rsX : Reduces V (v*s*x) 1 := by
    convert rX using 1
    ring
  have rsY : Reduces V (v*s*y) 1 := by rw [mul_assoc];exact rG
  have bad := g.last rows tiny (V.toSubring.mul_mem (as_member sv) g.mem)
    (W:=0) (G:=0) (d:=0) (f:=0)
    (by rw [mul_assoc];exact rU)
    (by rw [mul_pow,mul_assoc];exact rC)
    rsX rsY
    (by convert e using 1;ring)
    (by convert h using 1;ring)
  norm_num at bad

theorem constant {B : ℂ} (one : RankOne D w) (nb : B≠0)
    (dw : D w= -algebraMap ℂ F B-w^2)
    (rows : Rows D z w (algebraMap ℂ F B) x y) : ∃ b : ℂ, algebraMap ℂ F b=z := by
  suffices IsAlgebraic ℂ z from rootN1o this
  by_contra tr
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨V,lo,t⟩ := place_center ind (fun _ => 0)
  change ConstantsIn V at lo
  have sz : Reduces V z 0 := by
    rw [←map_zero (putConstant lo)]
    exact lo.shift (t ())
  have nz : z≠0 := by intro e;rw [e] at tr;exact tr isAlgebraic_zero
  by_cases mw : w∈V
  · obtain ⟨s,a,u,C,g⟩ := centerFinite one lo nz sz mw nb dw
    exact g.impossible rows
  · exact (centerInfinity one lo nz sz mw rfl dw).impossible rows

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
