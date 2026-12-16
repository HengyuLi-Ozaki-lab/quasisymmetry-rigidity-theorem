import JointCases152
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

noncomputable def faceN1p {F : Type} [Field F] (a D R Y : F) : F :=
  12*a^2*(24*D^2*R^3 - 4*D^2*R^2*Y + 24*D^2*R^2 - 16*D^2*R*Y^2 - 16*D^2*R*Y - 4*D^2*Y^3 - 8*D^2*Y^2 - R*Y + 4*R - Y^2 + 2*Y + 8)

theorem readN1p {F : Type} [Field F] {O : ValuationSubring F} { a c l p6 p8 D K1 B X1 X2 X3 X4 Z T Q N1 : F }
    {A C L P6 P8 d r y : ResidueField O}
    (ha : Reduces O a A) (hc : Reduces O c C) (hl : Reduces O l L)
    (h6 : Reduces O p6 P6) (h8 : Reduces O p8 P8) (hd : Reduces O D d)
    (hk : Reduces O K1 1) (hb : Reduces O B 0) (hx : Reduces O X1 1)
    (hx2 : Reduces O X2 r) (hx3 : Reduces O X3 (2*r^2)) (hx4 : Reduces O X4 (6*r^3))
    (hz : Reduces O Z 1) (hp : Reduces O T y)
    (hq : Reduces O Q ((y+r)*y)) (hr : Reduces O N1 ((y+2*r)*(y+r)*y)) :
    Reduces O (D*tailH2W0k a D B X1 X2 X3 X4 Z T Q N1 +
      K1*tailH3W0k a c l p6 p8 K1 B X1 X2 Z T Q) (faceN1p A d r y) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have pr := ((((((((((((num 24).mul (ha.pow 2)).mul (h6.pow 1)).mul (hb.pow 2)).mul (hk.pow 2)).mul (hz.pow 1)).neg).add (((((num 672).mul (ha.pow 2)).mul (hb.pow 4)).mul (hd.pow 2)).mul (hz.pow 1))).add (((((((num 192).mul (ha.pow 2)).mul (hb.pow 3)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hz.pow 1)).add (((((num 288).mul (ha.pow 2)).mul (hb.pow 3)).mul (hd.pow 2)).mul (hp.pow 1)))).add (((((((((num 120).mul (ha.pow 2)).mul (hb.pow 2)).mul (hd.pow 2)).mul (hx.pow 2)).mul (hz.pow 1)).neg).add (((((((num 552).mul (ha.pow 2)).mul (hb.pow 2)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hp.pow 1)).neg)).add (((((((num 168).mul (ha.pow 2)).mul (hb.pow 2)).mul (hd.pow 2)).mul (hx2.pow 1)).mul (hz.pow 1)).add ((((((num 264).mul (ha.pow 2)).mul (hb.pow 2)).mul (hd.pow 2)).mul (hq.pow 1)).neg)))).add ((((((((num 48).mul (ha.pow 2)).mul (hb.pow 2)).mul (hk.pow 2)).mul (hz.pow 1)).add ((((((num 168).mul (ha.pow 2)).mul (hb.pow 1)).mul (hd.pow 2)).mul (hx.pow 2)).mul (hp.pow 1))).add ((((((((num 144).mul (ha.pow 2)).mul (hb.pow 1)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hx2.pow 1)).mul (hz.pow 1)).add ((((((num 312).mul (ha.pow 2)).mul (hb.pow 1)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hq.pow 1)))).add ((((((((num 96).mul (ha.pow 2)).mul (hb.pow 1)).mul (hd.pow 2)).mul (hx2.pow 1)).mul (hp.pow 1)).add (((((((num 216).mul (ha.pow 2)).mul (hb.pow 1)).mul (hd.pow 2)).mul (hx3.pow 1)).mul (hz.pow 1)).neg)).add ((((((num 48).mul (ha.pow 2)).mul (hb.pow 1)).mul (hd.pow 2)).mul (hr.pow 1)).add (((((((num 72).mul (ha.pow 2)).mul (hb.pow 1)).mul (hk.pow 2)).mul (hx.pow 1)).mul (hz.pow 1)).neg))))).add ((((((((((num 12).mul (ha.pow 2)).mul (hb.pow 1)).mul (hk.pow 2)).mul (hp.pow 1)).neg).add ((((((num 96).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx.pow 2)).mul (hq.pow 1)).neg)).add ((((((((num 96).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hx2.pow 1)).mul (hp.pow 1)).neg).add ((((((num 96).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hx3.pow 1)).mul (hz.pow 1)))).add ((((((((num 48).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx.pow 1)).mul (hr.pow 1)).neg).add (((((num 96).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx2.pow 2)).mul (hz.pow 1))).add (((((((num 48).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx2.pow 1)).mul (hq.pow 1)).neg).add (((((num 48).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx3.pow 1)).mul (hp.pow 1))))).add ((((((((num 48).mul (ha.pow 2)).mul (hd.pow 2)).mul (hx4.pow 1)).mul (hz.pow 1)).add (((((num 96).mul (ha.pow 2)).mul (hk.pow 2)).mul (hx.pow 2)).mul (hz.pow 1))).add ((((((num 24).mul (ha.pow 2)).mul (hk.pow 2)).mul (hx.pow 1)).mul (hp.pow 1)).add (((((num 48).mul (ha.pow 2)).mul (hk.pow 2)).mul (hx2.pow 1)).mul (hz.pow 1)))).add (((((((num 12).mul (ha.pow 2)).mul (hk.pow 2)).mul (hq.pow 1)).neg).add (((((((num 6).mul (ha.pow 1)).mul (hc.pow 1)).mul (hl.pow 1)).mul (hb.pow 2)).mul (hk.pow 2)).mul (hz.pow 1))).add ((((((num 12).mul (hc.pow 1)).mul (h8.pow 1)).mul (hb.pow 2)).mul (hk.pow 2)).mul (hz.pow 1))))))
  simp only [Nat.cast_ofNat] at pr
  unfold tailH2W0k tailH3W0k faceN1p
  convert pr using 1 <;> ring

theorem factorN1p {F : Type} [Field F] (a c l p6 p8 D K1 B X1 X2 X3 X4 Z T Q N1 s : F) :
    D*tailH2W0k a D B X1 X2 X3 X4 (s*Z) (s*T) (s*Q) (s*N1) +
      K1*tailH3W0k a c l p6 p8 K1 B X1 X2 (s*Z) (s*T) (s*Q) =
    s*(D*tailH2W0k a D B X1 X2 X3 X4 Z T Q N1 +
      K1*tailH3W0k a c l p6 p8 K1 B X1 X2 Z T Q) := by
  unfold tailH2W0k tailH3W0k
  ring

end QSR.Integration.Ord.AxisField.Lower
