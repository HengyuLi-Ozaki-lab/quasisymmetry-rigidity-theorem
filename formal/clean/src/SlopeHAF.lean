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


theorem slopeH {aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 ss : K}
    {a b lam w t r5 r6 r7 r8 A B C D H F G L s : ResidueField O}
    (co : ConstantsIn O)
    (sq : 117*ss^2+580*aa^2=0) (ssq : 117*s^2+580*a^2=0)
    (na : a≠0) (nt : t≠0) (ns : s≠0) (ne : η≠0)
    (tiny : Tiny134 O (η^2) (scaledH2j aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 η))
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
    : 12*A + 120*B - 12*C + 72*D + 27*F - 27*G - 72*H + 75*(t*L) + 92*(w*L)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have v := (((((((((num O ρ 624).mul (la.pow 4)).mul ((lx.pow 4).mul (le.pow 2))).neg).add (((num O ρ 1352).mul (la.pow 4)).mul ((lx.pow 2).mul (lP.mul (le.pow 2))))).add (((((num O ρ 376).mul (la.pow 4)).mul (lx.mul (lN.mul (le.pow 2)))).neg).add (((((num O ρ 376).mul (la.pow 4)).mul ((lP.pow 2).mul (le.pow 2))).neg).add ((((num O ρ 24).mul (la.pow 4)).mul (lJ.mul (le.pow 2))).neg)))).add ((((((num O ρ 12).mul ((la.pow 3).mul lb)).mul ((lt.mul (lx.pow 2)).mul (ly.mul (le.pow 2)))).neg).add ((((num O ρ 24).mul ((la.pow 3).mul lb)).mul ((lt.mul lx).mul (lv.mul (le.pow 2)))).neg)).add ((((num O ρ 24).mul ((la.pow 3).mul lb)).mul ((lt.mul lP).mul (ly.mul (le.pow 2)))).add ((((((num O ρ 192).mul (la.pow 3)).mul (llam.mul lw)).mul ((lt.mul lx).mul (lP.mul (le.pow 2)))).neg).add (((num O ρ 72).mul ((la.pow 3).mul lt)).mul ((lr7.mul lx).mul (lP.mul (le.pow 2)))))))).add (((((((num O ρ 60).mul ((la.pow 2).mul (lw.pow 2))).mul ((lt.mul (lx.pow 2)).mul (ly.mul (le.pow 2)))).neg).add ((((num O ρ 60).mul ((la.pow 2).mul (lw.pow 2))).mul ((lt.mul lx).mul (lv.mul (le.pow 2)))).neg)).add ((((num O ρ 60).mul ((la.pow 2).mul (lw.pow 2))).mul ((lt.mul lP).mul (ly.mul (le.pow 2)))).add ((((num O ρ 60).mul ((la.pow 2).mul lw)).mul (((lt.pow 2).mul lx).mul (ly.mul (le.pow 2)))).add (((num O ρ 6).mul ((la.pow 2).mul lw)).mul ((lt.pow 2).mul (lv.mul (le.pow 2))))))).add (((((num O ρ 84).mul ((la.pow 2).mul lw)).mul ((lt.mul (lx.pow 2)).mul (lv.mul le))).add (((((num O ρ 72).mul (la.pow 2)).mul (lw.mul lt)).mul ((lx.mul lP).mul (ly.mul le))).add (((num O ρ 60).mul ((la.pow 2).mul lw)).mul ((lt.mul lx).mul (lg.mul le))))).add (((((num O ρ 60).mul ((la.pow 2).mul lw)).mul ((lt.mul lN).mul (ly.mul le))).neg).add ((((num O ρ 48).mul ((la.pow 2).mul (lt.pow 2))).mul ((lx.pow 2).mul (ly.mul le))).add (((num O ρ 12).mul ((la.pow 2).mul (lt.pow 2))).mul (lx.mul (lv.mul le)))))))).add (((((((num O ρ 24).mul ((la.pow 2).mul (lt.pow 2))).mul (lP.mul (ly.mul le))).add ((((num O ρ 6).mul (la.pow 2)).mul ((lt.pow 2).mul (lg.mul le))).neg)).add (((((num O ρ 48).mul (la.pow 2)).mul (lt.mul ((lx.pow 2).mul lg))).neg).add (((((num O ρ 48).mul ((la.pow 2).mul lt)).mul (lx.mul (lP.mul lv))).neg).add (((num O ρ 48).mul ((la.pow 2).mul lt)).mul (lx.mul (lN.mul ly)))))).add ((((((num O ρ 24).mul (la.pow 2)).mul (lt.mul (lx.mul li))).neg).add (((num O ρ 48).mul (la.pow 2)).mul (lt.mul ((lP.pow 2).mul ly)))).add (((((num O ρ 24).mul (la.pow 2)).mul (lt.mul (lP.mul lg))).neg).add ((((num O ρ 24).mul (la.pow 2)).mul (lt.mul (lN.mul lv))).add (((num O ρ 24).mul (la.pow 2)).mul (lt.mul (lJ.mul ly))))))).add (((((((num O ρ 96).mul (la.pow 2)).mul ((lx.pow 2).mul ((ly.pow 2).mul (le.pow 2)))).neg).add (((num O ρ 308).mul ((la.pow 2).mul lx)).mul (ly.mul (lv.mul (le.pow 2))))).add (((((num O ρ 18).mul (la.pow 2)).mul (lP.mul ((ly.pow 2).mul (le.pow 2)))).neg).add (((((num O ρ 82).mul (la.pow 2)).mul (ly.mul (lg.mul (le.pow 2)))).neg).add ((((num O ρ 70).mul (la.pow 2)).mul ((lv.pow 2).mul (le.pow 2))).neg)))).add ((((((num O ρ 3).mul (la.mul lb)).mul (lt.mul ((ly.pow 3).mul (le.pow 2)))).neg).add ((((((num O ρ 48).mul la).mul (llam.mul lw)).mul ((lt.mul ly).mul (lv.mul (le.pow 2)))).neg).add (((num O ρ 18).mul (la.mul lt)).mul ((lr7.mul ly).mul (lv.mul (le.pow 2)))))).add (((((num O ρ 15).mul (lw.pow 2)).mul (lt.mul ((ly.pow 3).mul (le.pow 2)))).neg).add ((((num O ρ 39).mul (lw.mul lt)).mul ((ly.pow 2).mul (lv.mul le))).add ((num O ρ 15).mul ((ly.pow 4).mul (le.pow 2)))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at v
  have f0 : scaledH2j aa bb ll ww tt l5 l6 l7 l8 1 (2/3) (8/9) (16/9) ss (2*ss/3) (8*ss/9) (16*ss/9) 0=0 := by
    unfold scaledH2j
    ring
  have elt := le.step
  rw [sub_zero] at elt
  have j := v.kill elt le.actual ne f0 tiny
  simp only [Nat.cast_ofNat,Nat.cast_one,mul_zero,zero_mul,add_zero,zero_add,neg_zero] at j
  have nz : 8*a^2*s*t/9 ≠ 0 := by
    apply div_ne_zero
    · repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero | norm_num
    · norm_num
  apply (mul_eq_zero.mp (show (8*a^2*s*t/9)*(12*A + 120*B - 12*C + 72*D + 27*F - 27*G - 72*H + 75*(t*L) + 92*(w*L))=0 from ?_)).resolve_left nz
  linear_combination j - (2*L*s*t*w/9) * ssq

end QSR.Integration.Ord.AxisField.Lower.CrossAF
