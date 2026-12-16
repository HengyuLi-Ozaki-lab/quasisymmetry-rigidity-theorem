import MultAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem slopeP {aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 ss : K}
    {a b lam w t r5 r6 r7 r8 A B C D H F G L s : ResidueField O}
    (co : ConstantsIn O)
    (sq : 117*ss^2+580*aa^2=0) (ssq : 117*s^2+580*a^2=0)
    (na : a≠0) (nt : t≠0) (ns : s≠0) (ne : η≠0)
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
    (lx : Lin O ρ x0 1 1 (-w*L))
    (lP : Lin O ρ x1 (2/3) (2/3) A)
    (lN : Lin O ρ x2 (8/9) (8/9) D)
    (lJ : Lin O ρ x3 (16/9) (16/9) F)
    (ly : Lin O ρ y0 ss s (s*B))
    (lv : Lin O ρ y1 (2*ss/3) (2*s/3) (s*C))
    (lg : Lin O ρ y2 (8*ss/9) (8*s/9) (s*H))
    (li : Lin O ρ y3 (16*ss/9) (16*s/9) (s*G))
    (le : Lin O ρ η 0 0 L)
    : -1404*A + 1160*B + 1740*C + 2106*D - 2610*H + 351*(t*L) - 156*(w*L)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have v := (((((((num O ρ 4).mul ((la.pow 3).mul lb)).mul (lt.mul ((lx.pow 2).mul (le.pow 2)))).add (((num O ρ 12).mul ((la.pow 2).mul lw)).mul ((lt.pow 2).mul (lx.mul (le.pow 2))))).add ((((num O ρ 8).mul ((la.pow 2).mul lw)).mul (lt.mul ((lx.pow 3).mul le))).add (((num O ρ 8).mul ((la.pow 2).mul lw)).mul ((lt.mul lx).mul (lP.mul le))))).add (((((num O ρ 4).mul (la.pow 2)).mul ((lt.pow 2).mul (lP.mul le))).add ((((num O ρ 32).mul (la.pow 2)).mul (lt.mul ((lx.pow 2).mul lP))).neg)).add ((((num O ρ 16).mul (la.pow 2)).mul (lt.mul (lx.mul lN))).add ((((num O ρ 16).mul (la.pow 2)).mul (lt.mul (lP.pow 2))).add ((((num O ρ 20).mul (la.pow 2)).mul ((lx.pow 2).mul (ly.mul (le.pow 2)))).neg))))).add ((((((num O ρ 28).mul (la.pow 2)).mul (lx.mul (lv.mul (le.pow 2)))).add (((num O ρ 4).mul (la.pow 2)).mul (lP.mul (ly.mul (le.pow 2))))).add (((((num O ρ 4).mul (la.pow 2)).mul (lg.mul (le.pow 2))).neg).add ((((num O ρ 1).mul (la.mul lb)).mul (lt.mul ((ly.pow 2).mul (le.pow 2)))).add (((num O ρ 2).mul (lw.mul lt)).mul (lx.mul ((ly.pow 2).mul le)))))).add (((((num O ρ 2).mul (lw.mul lt)).mul (ly.mul (lv.mul le))).add ((((num O ρ 8).mul lt).mul (lx.mul (ly.mul lv))).neg)).add ((((num O ρ 4).mul lt).mul (ly.mul lg)).add (((num O ρ 4).mul (lt.mul (lv.pow 2))).add ((num O ρ 3).mul ((ly.pow 3).mul (le.pow 2))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at v
  have f0 : scaledP2j aa bb ll ww tt l5 l6 l7 l8 1 (2/3) (8/9) (16/9) ss (2*ss/3) (8*ss/9) (16*ss/9) 0=0 := by
    unfold scaledP2j
    ring
  have elt := le.step
  rw [sub_zero] at elt
  have j := v.kill elt le.actual ne f0 tiny
  simp only [Nat.cast_ofNat,Nat.cast_one,mul_zero,zero_mul,add_zero,zero_add,neg_zero] at j
  have nz : 8*a^2*t/1053 ≠ 0 := by
    apply div_ne_zero
    · repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero | norm_num
    · norm_num
  apply (mul_eq_zero.mp (show (8*a^2*t/1053)*(-1404*A + 1160*B + 1740*C + 2106*D - 2610*H + 351*(t*L) - 156*(w*L))=0 from ?_)).resolve_left nz
  linear_combination j - (-16*B*t/1053 - 8*C*t/351 + 4*H*t/117 + 2*L*t*w/27) * ssq

end QSR.Integration.Ord.AxisField.Lower.CrossAF
