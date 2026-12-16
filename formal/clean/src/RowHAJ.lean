import QuadAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem rowH {aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 ss jj uu vv : K}
    {a b lam w t r5 r6 r7 r8 A R D H F G E Z S j : ResidueField O}
    (co : ConstantsIn O)
    (sq : 4*aa^2-ss^2=0) (sj : 4*aa*ll-ss*jj=0)
    (sq₀ : 4*a^2-S^2=0) (sj₀ : 4*a*lam-S*j=0) (jl₀ : 4*lam^2-j^2=0)
    (ns : S≠0) (nt : t≠0) (ne : η≠0)
    (ee : Reduces O (ρ*η^2) E) (re : Reduces O η 0)
    (rs : Reduces O (jj + tt/2 - 7*ww/2) (j + t/2 - 7*w/2))
    (rr : Reduces O (ρ*((2*uu^2 + 4*uu*vv + vv^2 - 2)-η*(jj + tt/2 - 7*ww/2))) R)
    (lu : Lin O (ρ*η) uu 1 1 (E*j/4 + E*t/8 - 7*E*w/8 - Z)) (lv₀ : Lin O (ρ*η) vv 0 0 Z)
    (ls : Reduces O ss S)
    (tiny : Tiny134 O (η^2) (scaledH2j aa bb ll ww tt l5 l6 l7 l8 x0 x1 x2 x3 y0 y1 y2 y3 η))
    (la : Quad O η ρ aa aa 0 aa 0 a 0 0 0 0)
    (lb : Quad O η ρ bb bb 0 bb 0 b 0 0 0 0)
    (llam : Quad O η ρ ll ll 0 ll 0 lam 0 0 0 0)
    (lw : Quad O η ρ ww ww 0 ww 0 w 0 0 0 0)
    (lt : Quad O η ρ tt tt 0 tt 0 t 0 0 0 0)
    (lr5 : Quad O η ρ l5 l5 0 l5 0 r5 0 0 0 0)
    (lr6 : Quad O η ρ l6 l6 0 l6 0 r6 0 0 0 0)
    (lr7 : Quad O η ρ l7 l7 0 l7 0 r7 0 0 0 0)
    (lr8 : Quad O η ρ l8 l8 0 l8 0 r8 0 0 0 0)
    (lx : Quad O η ρ x0 (1) (-ww) (1) (-ww) (1) (-w) (0) (0) (0))
    (lP : Quad O η ρ x1 (-uu*vv) (-tt/4 + ww/2) (0) (-tt/4 + ww/2) (0) (-t/4 + w/2) (-Z) (0) (A))
    (lN : Quad O η ρ x2 (2*uu*vv - vv^2) (-tt/2 - ww/2) (0) (-tt/2 - ww/2) (0) (-t/2 - w/2) (2*Z) (0) (D))
    (lJ : Quad O η ρ x3 (-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2) (-tt + ww) (0) (-tt + ww) (0) (-t + w) (-4*Z) (0) (F))
    (ly : Quad O η ρ y0 (ss*uu) (0) (ss) (0) (S) (0) (E*S*j/4 + E*S*t/8 - 7*E*S*w/8 - S*Z) (0) (0))
    (lv : Quad O η ρ y1 (ss*vv) (0) (0) (0) (0) (0) (S*Z) (0) (0))
    (lg : Quad O η ρ y2 (-ss*uu*vv^2 - 2*ss*vv) (ss*ww/2) (0) (ss*ww/2) (0) (S*w/2) (-2*S*Z) (0) (H*S))
    (li : Quad O η ρ y3 (8*ss*uu*vv^2 - ss*vv^3 + 4*ss*vv) (-ss*ww) (0) (-ss*ww) (0) (-S*w) (4*S*Z) (0) (G*S))
    (le : Quad O η ρ η (0) (1) (0) (1) (0) (1) (0) (0) (0))
    : 2*D - 8*E*S/t - E*a*b - E*t^2/8 + 5*E*w^2/4 + F - G - 2*H + Z*t/2 - 13*Z*w=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have l := (((((((((Quad.qnum O η ρ 624).mul ee re (((la.mul ee re la).mul ee re la).mul ee re la)).mul ee re ((((lx.mul ee re lx).mul ee re lx).mul ee re lx).mul ee re (le.mul ee re le))).neg).add (((Quad.qnum O η ρ 1352).mul ee re (((la.mul ee re la).mul ee re la).mul ee re la)).mul ee re ((lx.mul ee re lx).mul ee re (lP.mul ee re (le.mul ee re le))))).add (((((Quad.qnum O η ρ 376).mul ee re (((la.mul ee re la).mul ee re la).mul ee re la)).mul ee re (lx.mul ee re (lN.mul ee re (le.mul ee re le)))).neg).add (((((Quad.qnum O η ρ 376).mul ee re (((la.mul ee re la).mul ee re la).mul ee re la)).mul ee re ((lP.mul ee re lP).mul ee re (le.mul ee re le))).neg).add ((((Quad.qnum O η ρ 24).mul ee re (((la.mul ee re la).mul ee re la).mul ee re la)).mul ee re (lJ.mul ee re (le.mul ee re le))).neg)))).add ((((((Quad.qnum O η ρ 12).mul ee re (((la.mul ee re la).mul ee re la).mul ee re lb)).mul ee re ((lt.mul ee re (lx.mul ee re lx)).mul ee re (ly.mul ee re (le.mul ee re le)))).neg).add ((((Quad.qnum O η ρ 24).mul ee re (((la.mul ee re la).mul ee re la).mul ee re lb)).mul ee re ((lt.mul ee re lx).mul ee re (lv.mul ee re (le.mul ee re le)))).neg)).add ((((Quad.qnum O η ρ 24).mul ee re (((la.mul ee re la).mul ee re la).mul ee re lb)).mul ee re ((lt.mul ee re lP).mul ee re (ly.mul ee re (le.mul ee re le)))).add ((((((Quad.qnum O η ρ 192).mul ee re ((la.mul ee re la).mul ee re la)).mul ee re (llam.mul ee re lw)).mul ee re ((lt.mul ee re lx).mul ee re (lP.mul ee re (le.mul ee re le)))).neg).add (((Quad.qnum O η ρ 72).mul ee re (((la.mul ee re la).mul ee re la).mul ee re lt)).mul ee re ((lr7.mul ee re lx).mul ee re (lP.mul ee re (le.mul ee re le)))))))).add (((((((Quad.qnum O η ρ 60).mul ee re ((la.mul ee re la).mul ee re (lw.mul ee re lw))).mul ee re ((lt.mul ee re (lx.mul ee re lx)).mul ee re (ly.mul ee re (le.mul ee re le)))).neg).add ((((Quad.qnum O η ρ 60).mul ee re ((la.mul ee re la).mul ee re (lw.mul ee re lw))).mul ee re ((lt.mul ee re lx).mul ee re (lv.mul ee re (le.mul ee re le)))).neg)).add ((((Quad.qnum O η ρ 60).mul ee re ((la.mul ee re la).mul ee re (lw.mul ee re lw))).mul ee re ((lt.mul ee re lP).mul ee re (ly.mul ee re (le.mul ee re le)))).add ((((Quad.qnum O η ρ 60).mul ee re ((la.mul ee re la).mul ee re lw)).mul ee re (((lt.mul ee re lt).mul ee re lx).mul ee re (ly.mul ee re (le.mul ee re le)))).add (((Quad.qnum O η ρ 6).mul ee re ((la.mul ee re la).mul ee re lw)).mul ee re ((lt.mul ee re lt).mul ee re (lv.mul ee re (le.mul ee re le))))))).add (((((Quad.qnum O η ρ 84).mul ee re ((la.mul ee re la).mul ee re lw)).mul ee re ((lt.mul ee re (lx.mul ee re lx)).mul ee re (lv.mul ee re le))).add (((((Quad.qnum O η ρ 72).mul ee re (la.mul ee re la)).mul ee re (lw.mul ee re lt)).mul ee re ((lx.mul ee re lP).mul ee re (ly.mul ee re le))).add (((Quad.qnum O η ρ 60).mul ee re ((la.mul ee re la).mul ee re lw)).mul ee re ((lt.mul ee re lx).mul ee re (lg.mul ee re le))))).add (((((Quad.qnum O η ρ 60).mul ee re ((la.mul ee re la).mul ee re lw)).mul ee re ((lt.mul ee re lN).mul ee re (ly.mul ee re le))).neg).add ((((Quad.qnum O η ρ 48).mul ee re ((la.mul ee re la).mul ee re (lt.mul ee re lt))).mul ee re ((lx.mul ee re lx).mul ee re (ly.mul ee re le))).add (((Quad.qnum O η ρ 12).mul ee re ((la.mul ee re la).mul ee re (lt.mul ee re lt))).mul ee re (lx.mul ee re (lv.mul ee re le)))))))).add (((((((Quad.qnum O η ρ 24).mul ee re ((la.mul ee re la).mul ee re (lt.mul ee re lt))).mul ee re (lP.mul ee re (ly.mul ee re le))).add ((((Quad.qnum O η ρ 6).mul ee re (la.mul ee re la)).mul ee re ((lt.mul ee re lt).mul ee re (lg.mul ee re le))).neg)).add (((((Quad.qnum O η ρ 48).mul ee re (la.mul ee re la)).mul ee re (lt.mul ee re ((lx.mul ee re lx).mul ee re lg))).neg).add (((((Quad.qnum O η ρ 48).mul ee re ((la.mul ee re la).mul ee re lt)).mul ee re (lx.mul ee re (lP.mul ee re lv))).neg).add (((Quad.qnum O η ρ 48).mul ee re ((la.mul ee re la).mul ee re lt)).mul ee re (lx.mul ee re (lN.mul ee re ly)))))).add ((((((Quad.qnum O η ρ 24).mul ee re (la.mul ee re la)).mul ee re (lt.mul ee re (lx.mul ee re li))).neg).add (((Quad.qnum O η ρ 48).mul ee re (la.mul ee re la)).mul ee re (lt.mul ee re ((lP.mul ee re lP).mul ee re ly)))).add (((((Quad.qnum O η ρ 24).mul ee re (la.mul ee re la)).mul ee re (lt.mul ee re (lP.mul ee re lg))).neg).add ((((Quad.qnum O η ρ 24).mul ee re (la.mul ee re la)).mul ee re (lt.mul ee re (lN.mul ee re lv))).add (((Quad.qnum O η ρ 24).mul ee re (la.mul ee re la)).mul ee re (lt.mul ee re (lJ.mul ee re ly))))))).add (((((((Quad.qnum O η ρ 96).mul ee re (la.mul ee re la)).mul ee re ((lx.mul ee re lx).mul ee re ((ly.mul ee re ly).mul ee re (le.mul ee re le)))).neg).add (((Quad.qnum O η ρ 308).mul ee re ((la.mul ee re la).mul ee re lx)).mul ee re (ly.mul ee re (lv.mul ee re (le.mul ee re le))))).add (((((Quad.qnum O η ρ 18).mul ee re (la.mul ee re la)).mul ee re (lP.mul ee re ((ly.mul ee re ly).mul ee re (le.mul ee re le)))).neg).add (((((Quad.qnum O η ρ 82).mul ee re (la.mul ee re la)).mul ee re (ly.mul ee re (lg.mul ee re (le.mul ee re le)))).neg).add ((((Quad.qnum O η ρ 70).mul ee re (la.mul ee re la)).mul ee re ((lv.mul ee re lv).mul ee re (le.mul ee re le))).neg)))).add ((((((Quad.qnum O η ρ 3).mul ee re (la.mul ee re lb)).mul ee re (lt.mul ee re (((ly.mul ee re ly).mul ee re ly).mul ee re (le.mul ee re le)))).neg).add ((((((Quad.qnum O η ρ 48).mul ee re la).mul ee re (llam.mul ee re lw)).mul ee re ((lt.mul ee re ly).mul ee re (lv.mul ee re (le.mul ee re le)))).neg).add (((Quad.qnum O η ρ 18).mul ee re (la.mul ee re lt)).mul ee re ((lr7.mul ee re ly).mul ee re (lv.mul ee re (le.mul ee re le)))))).add (((((Quad.qnum O η ρ 15).mul ee re (lw.mul ee re lw)).mul ee re (lt.mul ee re (((ly.mul ee re ly).mul ee re ly).mul ee re (le.mul ee re le)))).neg).add ((((Quad.qnum O η ρ 39).mul ee re (lw.mul ee re lt)).mul ee re ((ly.mul ee re ly).mul ee re (lv.mul ee re le))).add ((Quad.qnum O η ρ 15).mul ee re ((((ly.mul ee re ly).mul ee re ly).mul ee re ly).mul ee re (le.mul ee re le)))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one,mul_zero,zero_mul,add_zero,zero_add,neg_zero] at l
  have lz := fixed (ρ*η) (Reduces.zero O)
  have j₀ := l.kill ee ne rs rr lz (by ring) (by ring) (by convert tiny using 1; unfold scaledH2j; ring)
  have nz : 6*S^3*t ≠ 0 := by
    repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero | norm_num
  apply (mul_eq_zero.mp (show (6*S^3*t)*(2*D - 8*E*S/t - E*a*b - E*t^2/8 + 5*E*w^2/4 + F - G - 2*H + Z*t/2 - 13*Z*w)=0 from ?_)).resolve_left nz
  have hc : (6*S^3*t)*(2*D - 8*E*S/t - E*a*b - E*t^2/8 + 5*E*w^2/4 + F - G - 2*H + Z*t/2 - 13*Z*w)=(12*D*S^3*t - 48*E*S^4 - 6*E*S^3*a*b*t - 3*E*S^3*t^3/4 + 15*E*S^3*t*w^2/2 + 6*F*S^3*t - 6*G*S^3*t - 12*H*S^3*t + 3*S^3*Z*t^2 - 78*S^3*Z*t*w) := by
    field_simp
    ring
  rw [hc]
  linear_combination j₀ - (12*D*S*t - 63*E*S^2 - 3*E*S*a*b*t - 3*E*S*t^3/4 + 45*E*S*t*w^2/2 - 156*E*a^2 + 6*F*S*t - 6*G*S*t - 12*H*S*t + 3*S*Z*t^2 - 117*S*Z*t*w)*sq₀

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
