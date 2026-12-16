import MoveAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem readP {aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 uu vv : K}
    {a b lam w t r5 r6 r7 r8 A R D H F G E u v : ResidueField O}
    (co : ConstantsIn O) (na : a≠0) (nt : t≠0) (ne : η≠0)
    (rr : Reduces O (ρ*(2*uu^2 + 4*uu*vv + vv^2 - 2)) R)
    (ru : Reduces O uu u) (rv : Reduces O vv v) (eq : 2*u^2 + 4*u*v + v^2 - 2=0)
    (tiny : Tiny134 O (η^2) (scaledP2j aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 η))
    (la : Lin O ρ aa aa a 0)
    (lb : Lin O ρ bb bb b 0)
    (llam : Lin O ρ ll ll lam 0)
    (lw : Lin O ρ ww ww w 0)
    (lt : Lin O ρ tt tt t 0)
    (lr5 : Lin O ρ l5 l5 r5 0)
    (lr6 : Lin O ρ l6 l6 r6 0)
    (lr7 : Lin O ρ l7 l7 r7 0)
    (lr8 : Lin O ρ l8 l8 r8 0)
    (lx : Lin O ρ x0 (1) (1) (-E*w))
    (lP : Lin O ρ x1 (-uu*vv) (-u*v) (A))
    (lN : Lin O ρ x2 (2*uu*vv - vv^2) (2*u*v - v^2) (D))
    (lJ : Lin O ρ x3 (-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2) (-2*u^2*v^2 + u*v^3 - 4*u*v + 6*v^2) (F))
    (ly : Lin O ρ y0 (2*aa*uu) (2*a*u) (0))
    (lv : Lin O ρ y1 (2*aa*vv) (2*a*v) (0))
    (lg : Lin O ρ y2 (-2*aa*uu*vv^2 - 4*aa*vv) (-2*a*u*v^2 - 4*a*v) (2*H*a))
    (li : Lin O ρ y3 (16*aa*uu*vv^2 - 2*aa*vv^3 + 8*aa*vv) (16*a*u*v^2 - 2*a*v^3 + 8*a*v) (2*G*a))
    (le : Lin O ρ η (0) (0) (E))
    : -2*A*u*v - 2*A + D - E*t*u*v/4 - 5*E*u*v*w + 3*E*v^2*w/4 + E*w + H*u=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have l := (((((((num O ρ 4).mul ((la.pow 3).mul lb)).mul (lt.mul ((lx.pow 2).mul (le.pow 2)))).add (((num O ρ 12).mul ((la.pow 2).mul lw)).mul ((lt.pow 2).mul (lx.mul (le.pow 2))))).add ((((num O ρ 8).mul ((la.pow 2).mul lw)).mul (lt.mul ((lx.pow 3).mul le))).add (((num O ρ 8).mul ((la.pow 2).mul lw)).mul ((lt.mul lx).mul (lP.mul le))))).add (((((num O ρ 4).mul (la.pow 2)).mul ((lt.pow 2).mul (lP.mul le))).add ((((num O ρ 32).mul (la.pow 2)).mul (lt.mul ((lx.pow 2).mul lP))).neg)).add ((((num O ρ 16).mul (la.pow 2)).mul (lt.mul (lx.mul lN))).add ((((num O ρ 16).mul (la.pow 2)).mul (lt.mul (lP.pow 2))).add ((((num O ρ 20).mul (la.pow 2)).mul ((lx.pow 2).mul (ly.mul (le.pow 2)))).neg))))).add ((((((num O ρ 28).mul (la.pow 2)).mul (lx.mul (lv.mul (le.pow 2)))).add (((num O ρ 4).mul (la.pow 2)).mul (lP.mul (ly.mul (le.pow 2))))).add (((((num O ρ 4).mul (la.pow 2)).mul (lg.mul (le.pow 2))).neg).add ((((num O ρ 1).mul (la.mul lb)).mul (lt.mul ((ly.pow 2).mul (le.pow 2)))).add (((num O ρ 2).mul (lw.mul lt)).mul (lx.mul ((ly.pow 2).mul le)))))).add (((((num O ρ 2).mul (lw.mul lt)).mul (ly.mul (lv.mul le))).add ((((num O ρ 8).mul lt).mul (lx.mul (ly.mul lv))).neg)).add ((((num O ρ 4).mul lt).mul (ly.mul lg)).add (((num O ρ 4).mul (lt.mul (lv.pow 2))).add ((num O ρ 3).mul ((ly.pow 3).mul (le.pow 2))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at l
  have lz := Reduces.zero O
  have ee := le.step
  rw [sub_zero] at ee
  have j := kill l rr lz (by ring) ee le.actual ne tiny
  simp only [Nat.cast_ofNat,Nat.cast_one,mul_zero,zero_mul,add_zero,zero_add,neg_zero] at j
  have nz : 16*a^2*t ≠ 0 := by
    repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero | norm_num
  apply (mul_eq_zero.mp (show (16*a^2*t)*(-2*A*u*v - 2*A + D - E*t*u*v/4 - 5*E*u*v*w + 3*E*v^2*w/4 + E*w + H*u)=0 from ?_)).resolve_left nz
  linear_combination j - (4*E*a^2*t*w)*eq

end QSR.Integration.Ord.AxisField.Lower.CrossAM
