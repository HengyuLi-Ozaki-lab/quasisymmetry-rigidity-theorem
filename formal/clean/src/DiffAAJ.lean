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


theorem diffA {xx1 xx2 xx3 yy2 yy3 uu vv tt ww jj wwd : K}
    {a b w t A R D H F G E Z S j : ResidueField O}
    (co : ConstantsIn O)
    (nt : t≠0) (ee : Reduces O (ρ*η^2) E) (re : Reduces O η 0)
    (rs : Reduces O (jj + tt/2 - 7*ww/2) (j + t/2 - 7*w/2))
    (rr : Reduces O (ρ*((2*uu^2 + 4*uu*vv + vv^2 - 2)-η*(jj + tt/2 - 7*ww/2))) R)
    (lu : Quad O η ρ uu (uu) (0) (1) (0) (1) (0) (E*j/4 + E*t/8 - 7*E*w/8 - Z) (0) (0))
    (lv : Quad O η ρ vv (vv) (0) (0) (0) (0) (0) (Z) (0) (0))
    (lxx1 : Quad O η ρ xx1 (-uu*vv) (-tt/4 + ww/2) (0) (-tt/4 + ww/2) (0) (-t/4 + w/2) (-Z) (0) (A))
    (lxx2 : Quad O η ρ xx2 (2*uu*vv - vv^2) (-tt/2 - ww/2) (0) (-tt/2 - ww/2) (0) (-t/2 - w/2) (2*Z) (0) (D))
    (lxx3 : Quad O η ρ xx3 (-2*uu^2*vv^2 + uu*vv^3 - 4*uu*vv + 6*vv^2) (-tt + ww) (0) (-tt + ww) (0) (-t + w) (-4*Z) (0) (F))
    (lyy2 : Quad O η ρ yy2 (-uu*vv^2 - 2*vv) (ww/2) (0) (ww/2) (0) (w/2) (-2*Z) (0) (H))
    (lyy3 : Quad O η ρ yy3 (8*uu*vv^2 - vv^3 + 4*vv) (-ww) (0) (-ww) (0) (-w) (4*Z) (0) (G))
    (lt : Quad O η ρ tt (tt) (0) (tt) (0) (t) (0) (0) (0) (0))
    (lw : Quad O η ρ ww (ww) (0) (ww) (0) (w) (0) (0) (0) (0))
    (lj : Quad O η ρ jj (jj) (0) (jj) (0) (j) (0) (0) (0) (0))
    (lWD : Quad O η ρ wwd (wwd) (0) (wwd) (0) (S/t-w^2-a*b) (0) (0) (0) (0))
    (le : Quad O η ρ η (0) (1) (0) (1) (0) (1) (0) (0) (0))
    : Reduces O (ρ*(-tt*wwd*η^3/2 - tt*xx1*η/2 + tt*η/2 - 3*uu*vv*wwd*η^2 - 3*uu*vv*xx1 + uu*yy2 + vv^2 + ww*wwd*η^3/2 + ww*xx1*η/2 - 2*wwd*xx1*η^2 - wwd*η^2/2 - 2*xx1^2 + xx2)) (D - E*S/(2*t) + E*a*b/2 + E*j*w/8 + 3*E*t*w/16 - 3*E*w^2/16 + H + Z*t/4 - Z*w/2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have l := (((((((((((((((lWD.neg).mul ee re ((le.mul ee re le).mul ee re le)).mul ee re lt).add ((lWD.mul ee re ((le.mul ee re le).mul ee re le)).mul ee re lw)).add ((((((Quad.qnum O η ρ 6).mul ee re lWD).mul ee re (le.mul ee re le)).mul ee re lu).mul ee re lv).neg)).add (((((Quad.qnum O η ρ 4).mul ee re lWD).mul ee re (le.mul ee re le)).mul ee re lxx1).neg)).add ((lWD.mul ee re (le.mul ee re le)).neg)).add (((le.mul ee re lt).mul ee re lxx1).neg)).add (le.mul ee re lt)).add ((le.mul ee re lw).mul ee re lxx1)).add (((((Quad.qnum O η ρ 6).mul ee re lu).mul ee re lv).mul ee re lxx1).neg)).add (((Quad.qnum O η ρ 2).mul ee re lu).mul ee re lyy2)).add ((Quad.qnum O η ρ 2).mul ee re (lv.mul ee re lv))).add (((Quad.qnum O η ρ 4).mul ee re (lxx1.mul ee re lxx1)).neg)).add ((Quad.qnum O η ρ 2).mul ee re lxx2))
  simp only [Nat.cast_ofNat,Nat.cast_one,mul_zero,zero_mul,add_zero,zero_add,neg_zero] at l
  have lz := fixed (ρ*η) (Reduces.zero O)
  have j₀ := l.close rs rr lz (by ring) (by ring)
  have box := co.specialize ((1:ℂ)/2)
  simp only [map_div₀,map_one,map_ofNat] at box
  convert box.mul j₀ using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
