import ScaleAD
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

theorem Center.logZ (g : Center V D s z w c a u C)
    (rows : Rows D z w c x y) (rA : Reduces V (s*(x-y)) A) :
    Reduces V (s*D z/z) (2*A) := by
  have i := (numV V 2).mul rA
  simp only [Nat.cast_ofNat] at i
  rw [rows.1]
  have nz := g.nz
  convert i using 1
  field_simp
  <;> ring

theorem Center.cubic (g : Center V D s z w c a u C)
    (rows : Rows D z w c x y) (rA : Reduces V (s*(x-y)) A)
    (ha : a=1) (hu : u=1) (pa : A=1 ∨ 2*A=1) :
    Reduces V (z^2*w) 0 := by
  letI : CharZero (ResidueField V) := g.co.characteristic
  have tz := g.logZ rows rA
  have nx := g.nz
  have nz := mul_ne_zero nx nx
  have rz := sumLog g.toLogPlace nx nx tz tz
  have rw := g.shear
  rw [hu] at rw
  have nw := right_ne_zero_of_mul (rw.nonzero one_ne_zero)
  have dx := g.scaled rw g.rate
  have l := dx.div rw one_ne_zero
  rw [div_one,mul_one,ha] at l
  have tw : Reduces V (s*D w/w) (-1) := by
    have ns := g.ns
    convert l using 1
    field_simp
    <;> ring
  have r := sumLog g.toLogPlace nz nw rz tw
  rw [←pow_two] at r
  apply g.shrink r
  rcases pa with p|p
  · exact ⟨3,by norm_num,by rw [p];norm_num⟩
  exact ⟨1,by norm_num,by rw [p];norm_num⟩

theorem posNo {F : Type} [Field F] [CharZero F] {A : F} (p : PosIW1i (2*A)) :
    A≠0 ∧ 8*A+4≠0 ∧ 8+32*A≠0 ∧ 4*A+3≠0 := by
  obtain ⟨r,hr,er⟩ := p
  have e : A=(r:F)/2 := by linear_combination er/2
  rw [e]
  have b : (4:ℚ)*r+4≠0 := by positivity
  have c : 8+16*r≠0 := by positivity
  have d : 2*r+3≠0 := by positivity
  have n : (r:F)≠0 := Rat.cast_ne_zero.mpr hr.ne'
  refine ⟨div_ne_zero n (by norm_num),?_,?_,?_⟩
  · have z : (((4*r+4:ℚ)):F)≠0 := Rat.cast_ne_zero.mpr b
    push_cast at z
    convert z using 1
    ring
  · have z : (((8+16*r:ℚ)):F)≠0 := Rat.cast_ne_zero.mpr c
    push_cast at z
    convert z using 1
    ring
  · have z : (((2*r+3:ℚ)):F)≠0 := Rat.cast_ne_zero.mpr d
    push_cast at z
    convert z using 1
    ring

theorem Center.bounded (g : Center V D s z w c a u C)
    (rows : Rows D z w c x y) (my : s*y∈V) : False := by
  letI : CharZero (ResidueField V) := g.co.characteristic
  obtain ⟨A,rA,pa⟩ := g.drive rows
  obtain ⟨Y,rY⟩ := datum _ my
  have rX : Reduces V (s*x) (A+Y) := by
    have p := rA.add rY
    rwa [mul_sub,sub_add_cancel] at p
  have dx := g.scaled rX g.rate
  have dy := g.scaled rY g.rate
  have i := Reduces.one V
  obtain ⟨p,q⟩ := g.first rows i rA (i.mul rY) (i.mul dx) (i.mul dy)
  simp only [one_mul] at p q
  have e := ((numV V 9).mul rY).mul (smallMul g.small my)
  simp only [Nat.cast_ofNat,mul_zero] at e
  have b := neg_eq_zero.mp (q.unique e)
  have last (sm : Reduces V (z^2*w) 0) :=
    g.last rows sm g.mem g.shear g.param rX rY dx dy
  obtain ⟨na,n1,n2,n3⟩ := posNo pa
  rcases g.cases with ⟨ha,hu,hc,mw⟩|⟨ha,hu,hc,mw⟩|⟨ha,hu,hc⟩
  · have t := g.small.pow 2
    rw [zero_pow (by decide : 2≠0)] at t
    have e := last (smallMul t mw)
    rw [ha,hu,hc] at p e
    have v : Y=0 := (mul_eq_zero.mp (show (8*A+4)*Y=0 by linear_combination -p)).resolve_left n1
    rw [v] at e
    apply mul_ne_zero na n2
    linear_combination -e
  · have u0 : u= -1/2 := by linear_combination hu/2
    have c0 : C= -1/4 := by rw [u0] at hc;linear_combination hc
    rw [ha,u0,c0] at p b
    have y0 : Y= -2/13 := by linear_combination -(2*p+b)/13
    rw [y0] at p
    apply n3
    linear_combination 52*p/3
  · rw [ha,hu,hc] at p b
    have y0 : Y=5/13 := by linear_combination (2*p+b)/26
    rw [y0] at p
    have a0 : A=1 := by linear_combination -13*p/14
    have e := last (g.cubic rows rA ha hu (Or.inl a0))
    rw [a0,y0,ha,hu,hc] at e
    norm_num at e

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
