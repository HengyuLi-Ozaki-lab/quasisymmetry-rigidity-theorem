import Cancel91
import Variation91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

theorem linear91P0 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xp xq xee xa xw xY ν : F} {y : Fin 13 → ResidueField O} {p a w : ResidueField O}
    (nv : 2*p^2=1) (en : xp=ν-2*xY)
    (hd : Variation91 O σ xd (cd90 xY ν) (1/2) ((y 0)))
    (hf : Variation91 O σ xf (cf90 xY ν) (1/4-p^2) ((y 1)))
    (hp : Variation91 O σ xp xp (p) (0))
    (hq : Variation91 O σ xq (cq90 xY ν) (-3*p) ((y 6)))
    (hee : Variation91 O σ xee 0 (0) ((y 12)))
    (ha : Variation91 O σ xa xa (a) (0))
    (hw : Variation91 O σ xw xw (w) (0))
    (hY : Variation91 O σ xY xY (0) (0))
    (shift : form91P0 1 xd xf xp xq xee xa xw xY = xee*Z)
    (low : Reduces O Z 0) : 5*a*w*(y 12)/2-5*(y 0)+2*(y 1) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := (((((num 4).mul (hd.pow 2)).add (((num 4).mul (hp.pow 2)).add ((num 5).mul (hx.pow 4)))).add ((((num 14).neg).mul (hd.mul (hx.pow 2))).add (((num 2).mul ((hY.pow 2).mul (hx.pow 2))).add ((num 4).mul (hY.mul hq))))).add ((((num 4).mul (hd.mul (hY.pow 2))).add (((num 4).mul (hf.mul hx)).add (((num 12).mul hY).mul (hp.mul hx)))).add (((((num 12).neg).mul ha).mul (hee.mul (hw.mul (hx.pow 3)))).add (((((num 8).neg).mul ha).mul (hee.mul (hf.mul hw))).add (((num 30).mul (ha.mul hd)).mul (hee.mul (hw.mul hx)))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form91P0 1 (cd90 xY ν) (cf90 xY ν) xp (cq90 xY ν) 0 xa xw xY = 0 := by
    rw [en]
    exact cancel91P0 _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(4*a*w*(y 12))*nv)/2

theorem linear91P1 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xp xq xr xee xa xw xY ν : F} {y : Fin 13 → ResidueField O} {p a w : ResidueField O}
    (nv : 2*p^2=1) (en : xp=ν-2*xY)
    (hd : Variation91 O σ xd (cd90 xY ν) (1/2) ((y 0)))
    (hf : Variation91 O σ xf (cf90 xY ν) (1/4-p^2) ((y 1)))
    (hz : Variation91 O σ xz (cz90 xY ν) (p^2+1/8) ((y 2)))
    (hp : Variation91 O σ xp xp (p) (0))
    (hq : Variation91 O σ xq (cq90 xY ν) (-3*p) ((y 6)))
    (hr : Variation91 O σ xr (cr90 xY ν) (-p^3+7*p) ((y 7)))
    (hee : Variation91 O σ xee 0 (0) ((y 12)))
    (ha : Variation91 O σ xa xa (a) (0))
    (hw : Variation91 O σ xw xw (w) (0))
    (hY : Variation91 O σ xY xY (0) (0))
    (shift : form91P1 1 xd xf xz xp xq xr xee xa xw xY = xee*Z)
    (low : Reduces O Z 0) : -2*a*w*(y 12)+6*p*(y 6)+3*(y 0)-6*(y 1)+2*(y 2) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := (((((((num 10).neg).mul (hx.pow 5)).add (((num 32).neg).mul (hx.mul (hd.pow 2)))).add ((((num 18).neg).mul (hf.mul (hx.pow 2))).add (((num 2).mul ((hY.pow 2).mul (hx.pow 3))).add ((num 4).mul (hY.mul hr))))).add ((((num 4).mul (hf.mul (hY.pow 2))).add ((num 4).mul (hx.mul hz))).add (((num 12).mul (hd.mul hf)).add (((num 12).mul (hp.mul hq)).add ((num 20).mul (hx.mul (hp.pow 2))))))).add (((((num 41).mul (hd.mul (hx.pow 3))).add (((num 10).mul hd).mul (hx.mul (hY.pow 2)))).add ((((num 20).mul hY).mul (hd.mul hp)).add ((((num 20).mul hY).mul (hq.mul hx)).add (((num 22).mul hY).mul (hp.mul (hx.pow 2)))))).add ((((((num 8).neg).mul ha).mul (hee.mul (hw.mul hz))).add ((((num 18).mul ha).mul (hee.mul (hw.mul (hx.pow 4)))).add (((num 30).mul ha).mul (hee.mul (hw.mul (hd.pow 2)))))).add ((((num 34).mul ha).mul (hee.mul (hw.mul (hp.pow 2)))).add (((((num 66).neg).mul (ha.mul hd)).mul (hee.mul (hw.mul (hx.pow 2)))).add (((num 34).mul (ha.mul hee)).mul (hf.mul (hw.mul hx))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form91P1 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) xp (cq90 xY ν) (cr90 xY ν) 0 xa xw xY = 0 := by
    rw [en]
    exact cancel91P1 _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(-4*a*w*(y 12)-6*(y 0))*nv)/2

theorem linear91P2 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xM xp xq xr xN xee xa xw xY ν : F} {y : Fin 13 → ResidueField O} {p a w : ResidueField O}
    (nv : 2*p^2=1) (en : xp=ν-2*xY)
    (hd : Variation91 O σ xd (cd90 xY ν) (1/2) ((y 0)))
    (hf : Variation91 O σ xf (cf90 xY ν) (1/4-p^2) ((y 1)))
    (hz : Variation91 O σ xz (cz90 xY ν) (p^2+1/8) ((y 2)))
    (hM : Variation91 O σ xM (cM90 xY ν) (p^4-2*p^2+1/16) ((y 3)))
    (hp : Variation91 O σ xp xp (p) (0))
    (hq : Variation91 O σ xq (cq90 xY ν) (-3*p) ((y 6)))
    (hr : Variation91 O σ xr (cr90 xY ν) (-p^3+7*p) ((y 7)))
    (hN : Variation91 O σ xN (cN90 xY ν) (15*p^3-15*p) ((y 8)))
    (hee : Variation91 O σ xee 0 (0) ((y 12)))
    (ha : Variation91 O σ xa xa (a) (0))
    (hw : Variation91 O σ xw xw (w) (0))
    (hY : Variation91 O σ xY xY (0) (0))
    (shift : form91P2 1 xd xf xz xM xp xq xr xN xee xa xw xY = xee*Z)
    (low : Reduces O Z 0) : 3*a*w*(y 12)/4+6*p*(y 6)+8*p*(y 7)+73*(y 0)/2+3*(y 1)-7*(y 2)+2*(y 3) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := ((((((((num 32).neg).mul (hd.pow 3)).add ((num 12).mul (hf.pow 2))).add (((num 12).mul (hq.pow 2)).add ((num 25).mul (hx.pow 6)))).add ((((hY.pow 2).mul (hx.pow 4)).add (((num 132).neg).mul (hd.mul (hx.pow 4)))).add ((((num 22).neg).mul (hz.mul (hx.pow 2))).add (((num 4).mul (hM.mul hx)).add ((num 4).mul (hN.mul hY)))))).add (((((num 4).mul (hz.mul (hY.pow 2))).add ((num 10).mul ((hY.pow 2).mul (hd.pow 2)))).add (((num 16).mul (hd.mul hz)).add ((num 16).mul (hp.mul hr)))).add ((((num 40).mul (hd.mul (hp.pow 2))).add ((num 52).mul ((hp.pow 2).mul (hx.pow 2)))).add (((num 68).mul (hf.mul (hx.pow 3))).add (((num 171).mul ((hd.pow 2).mul (hx.pow 2))).add ((((num 112).neg).mul hd).mul (hf.mul hx))))))).add (((((((num 16).mul hd).mul ((hY.pow 2).mul (hx.pow 2))).add (((num 16).mul hf).mul (hx.mul (hY.pow 2)))).add ((((num 26).mul hY).mul (hp.mul (hx.pow 3))).add (((num 28).mul hY).mul (hf.mul hp)))).add (((((num 28).mul hY).mul (hr.mul hx)).add (((num 40).mul hY).mul (hd.mul hq))).add ((((num 52).mul hY).mul (hq.mul (hx.pow 2))).add ((((num 84).mul hp).mul (hq.mul hx)).add ((((num 36).neg).mul ha).mul (hee.mul (hw.mul (hx.pow 5)))))))).add (((((((num 8).neg).mul hM).mul (ha.mul (hee.mul hw))).add (((num 94).mul hY).mul (hd.mul (hp.mul hx)))).add (((((num 162).neg).mul (ha.mul hee)).mul (hw.mul (hx.mul (hd.pow 2)))).add ((((num 100).neg).mul (ha.mul hee)).mul (hf.mul (hw.mul (hx.pow 2)))))).add (((((num 38).mul (ha.mul hee)).mul (hw.mul (hx.mul hz))).add (((num 94).mul (ha.mul hd)).mul (hee.mul (hf.mul hw)))).add ((((num 110).mul (ha.mul hee)).mul (hp.mul (hq.mul hw))).add ((((num 171).mul (ha.mul hd)).mul (hee.mul (hw.mul (hx.pow 3)))).add (((num 230).mul (ha.mul hee)).mul (hw.mul (hx.mul (hp.pow 2))))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form91P2 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) xp (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) 0 xa xw xY = 0 := by
    rw [en]
    exact cancel91P2 _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(-4*a*p^2*w*(y 12)+3*a*w*(y 12)/2+84*(y 0)-12*(y 1))*nv)/2

theorem linear91P3 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xM xL xp xq xr xN xT xee xa xw xY ν : F} {y : Fin 13 → ResidueField O} {p a w : ResidueField O}
    (nv : 2*p^2=1) (en : xp=ν-2*xY)
    (hd : Variation91 O σ xd (cd90 xY ν) (1/2) ((y 0)))
    (hf : Variation91 O σ xf (cf90 xY ν) (1/4-p^2) ((y 1)))
    (hz : Variation91 O σ xz (cz90 xY ν) (p^2+1/8) ((y 2)))
    (hM : Variation91 O σ xM (cM90 xY ν) (p^4-2*p^2+1/16) ((y 3)))
    (hL : Variation91 O σ xL (cL90 xY ν) (-7*p^4+11*p^2/4+1/32) ((y 4)))
    (hp : Variation91 O σ xp xp (p) (0))
    (hq : Variation91 O σ xq (cq90 xY ν) (-3*p) ((y 6)))
    (hr : Variation91 O σ xr (cr90 xY ν) (-p^3+7*p) ((y 7)))
    (hN : Variation91 O σ xN (cN90 xY ν) (15*p^3-15*p) ((y 8)))
    (hT : Variation91 O σ xT (cT90 xY ν) (p^5-122*p^3+31*p) ((y 9)))
    (hee : Variation91 O σ xee 0 (0) ((y 12)))
    (ha : Variation91 O σ xa xa (a) (0))
    (hw : Variation91 O σ xw xw (w) (0))
    (hY : Variation91 O σ xY xY (0) (0))
    (shift : form91P3 1 xd xf xz xM xL xp xq xr xN xT xee xa xw xY = xee*Z)
    (low : Reduces O Z 0) : 11*a*w*(y 12)/4-2*p*(y 6)+12*p*(y 7)+10*p*(y 8)-2089*(y 0)/8+79*(y 1)+5*(y 2)/2-8*(y 3)+2*(y 4) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := ((((((((num 75).neg).mul (hx.pow 7)).add ((((num 870).neg).mul ((hd.pow 2).mul (hx.pow 3))).add (((num 268).neg).mul (hf.mul (hx.pow 4))))).add (((((num 208).neg).mul (hf.mul (hd.pow 2))).add (((num 124).neg).mul (hx.mul (hf.pow 2)))).add ((((num 26).neg).mul (hM.mul (hx.pow 2))).add ((num 4).mul (hL.mul hx))))).add ((((num 4).mul (hM.mul (hY.pow 2))).add (((num 4).mul (hT.mul hY)).add ((num 20).mul (hM.mul hd)))).add ((((num 20).mul (hN.mul hp)).add ((num 40).mul (hf.mul hz))).add (((num 40).mul (hq.mul hr)).add ((num 68).mul (hf.mul (hp.pow 2))))))).add (((((num 78).mul ((hp.pow 2).mul (hx.pow 3))).add (((num 101).mul (hz.mul (hx.pow 3))).add ((num 108).mul (hx.mul (hq.pow 2))))).add ((((num 390).mul (hx.mul (hd.pow 3))).add ((num 480).mul (hd.mul (hx.pow 5)))).add (((((num 172).neg).mul hd).mul (hx.mul hz)).add (((num 12).mul hd).mul ((hY.pow 2).mul (hx.pow 3)))))).add (((((num 15).mul hY).mul (hp.mul (hx.pow 4))).add ((((num 22).mul hx).mul (hz.mul (hY.pow 2))).add (((num 32).mul hf).mul ((hY.pow 2).mul (hx.pow 2))))).add (((((num 36).mul hN).mul (hY.mul hx)).add (((num 36).mul hY).mul (hp.mul hz))).add ((((num 36).mul hd).mul (hf.mul (hY.pow 2))).add (((num 42).mul hx).mul ((hY.pow 2).mul (hd.pow 2)))))))).add (((((((num 68).mul hY).mul (hd.mul hr)).add ((((num 68).mul hY).mul (hf.mul hq)).add (((num 78).mul hY).mul (hq.mul (hx.pow 3))))).add (((((num 94).mul hY).mul (hr.mul (hx.pow 2))).add (((num 114).mul hY).mul (hp.mul (hd.pow 2)))).add ((((num 144).mul hp).mul (hr.mul hx)).add (((num 204).mul hd).mul (hp.mul hq))))).add (((((num 258).mul hd).mul (hx.mul (hp.pow 2))).add ((((num 282).mul hp).mul (hq.mul (hx.pow 2))).add (((num 714).mul hd).mul (hf.mul (hx.pow 2))))).add ((((((num 162).neg).mul ha).mul (hee.mul (hw.mul (hd.pow 3)))).add ((((num 8).neg).mul hL).mul (ha.mul (hee.mul hw)))).add ((((num 90).mul ha).mul (hee.mul (hw.mul (hx.pow 6)))).add (((num 94).mul ha).mul (hee.mul (hw.mul (hf.pow 2)))))))).add ((((((num 110).mul ha).mul (hee.mul (hw.mul (hq.pow 2)))).add ((((num 168).mul hY).mul (hf.mul (hp.mul hx))).add (((num 204).mul hY).mul (hd.mul (hp.mul (hx.pow 2)))))).add (((((num 258).mul hY).mul (hd.mul (hq.mul hx))).add ((((num 522).neg).mul (ha.mul hd)).mul (hee.mul (hw.mul (hx.pow 4))))).add (((((num 138).neg).mul (ha.mul hee)).mul (hw.mul (hz.mul (hx.pow 2)))).add (((num 42).mul (hM.mul ha)).mul (hee.mul (hw.mul hx)))))).add ((((((num 132).mul (ha.mul hd)).mul (hee.mul (hw.mul hz))).add (((num 160).mul (ha.mul hee)).mul (hp.mul (hr.mul hw)))).add ((((num 321).mul (ha.mul hee)).mul (hf.mul (hw.mul (hx.pow 3)))).add (((num 534).mul (ha.mul hd)).mul (hee.mul (hw.mul (hp.pow 2)))))).add (((((num 753).mul (ha.mul hee)).mul (hw.mul ((hp.pow 2).mul (hx.pow 2)))).add (((num 756).mul (ha.mul hee)).mul (hw.mul ((hd.pow 2).mul (hx.pow 2))))).add (((((num 618).neg).mul (ha.mul hd)).mul ((hee.mul hf).mul (hw.mul hx))).add (((num 966).mul (ha.mul hee)).mul ((hp.mul hq).mul (hw.mul hx)))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form91P3 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) xp (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) 0 xa xw xY = 0 := by
    rw [en]
    exact cancel91P3 _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(16*a*p^2*w*(y 12)+11*a*w*(y 12)/2+10*p^2*(y 0)-20*p*(y 6)-531*(y 0)+178*(y 1)-20*(y 2))*nv)/2

theorem linear91P4 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY ν : F} {y : Fin 13 → ResidueField O} {p a w : ResidueField O}
    (nv : 2*p^2=1) (en : xp=ν-2*xY)
    (hd : Variation91 O σ xd (cd90 xY ν) (1/2) ((y 0)))
    (hf : Variation91 O σ xf (cf90 xY ν) (1/4-p^2) ((y 1)))
    (hz : Variation91 O σ xz (cz90 xY ν) (p^2+1/8) ((y 2)))
    (hM : Variation91 O σ xM (cM90 xY ν) (p^4-2*p^2+1/16) ((y 3)))
    (hL : Variation91 O σ xL (cL90 xY ν) (-7*p^4+11*p^2/4+1/32) ((y 4)))
    (hU : Variation91 O σ xU (cU90 xY ν) (-p^6+159*p^4/4-69*p^2/16+1/64) ((y 5)))
    (hp : Variation91 O σ xp xp (p) (0))
    (hq : Variation91 O σ xq (cq90 xY ν) (-3*p) ((y 6)))
    (hr : Variation91 O σ xr (cr90 xY ν) (-p^3+7*p) ((y 7)))
    (hN : Variation91 O σ xN (cN90 xY ν) (15*p^3-15*p) ((y 8)))
    (hT : Variation91 O σ xT (cT90 xY ν) (p^5-122*p^3+31*p) ((y 9)))
    (hV : Variation91 O σ xV (cV90 xY ν) (-63*p^5+756*p^3-63*p) ((y 10)))
    (hee : Variation91 O σ xee 0 (0) ((y 12)))
    (ha : Variation91 O σ xa xa (a) (0))
    (hw : Variation91 O σ xw xw (w) (0))
    (hY : Variation91 O σ xY xY (0) (0))
    (shift : form91P4 1 xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY = xee*Z)
    (low : Reduces O Z 0) : -105*a*w*(y 12)/8+23*p*(y 6)+20*p*(y 8)+12*p*(y 9)+16833*(y 0)/16-4937*(y 1)/8+579*(y 2)/4+3*(y 3)/2-9*(y 4)+2*(y 5) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := ((((((((num 80).mul (hr.pow 2)).add ((num 80).mul (hz.pow 2))).add (((num 525).mul (hx.pow 8)).add (((num 780).mul (hd.pow 4)).add (((num 6780).neg).mul ((hd.pow 3).mul (hx.pow 2)))))).add (((((num 3930).neg).mul (hd.mul (hx.pow 6))).add ((((num 1080).neg).mul (hd.mul (hf.pow 2))).add (((num 940).neg).mul (hz.mul (hx.pow 4))))).add ((((num 760).neg).mul (hz.mul (hd.pow 2))).add ((((num 60).neg).mul (hL.mul (hx.pow 2))).add ((num 8).mul (hL.mul (hY.pow 2))))))).add (((((num 8).mul (hU.mul hx)).add ((num 8).mul (hV.mul hY))).add (((num 48).mul (hL.mul hd)).add (((num 48).mul (hT.mul hp)).add ((num 72).mul ((hY.pow 2).mul (hf.pow 2)))))).add ((((num 84).mul ((hY.pow 2).mul (hd.pow 3))).add (((num 108).mul ((hp.pow 2).mul (hx.pow 4))).add ((num 120).mul (hM.mul hf)))).add (((num 120).mul (hN.mul hq)).add (((num 208).mul (hz.mul (hp.pow 2))).add ((num 280).mul (hM.mul (hx.pow 3)))))))).add ((((((num 624).mul (hd.mul (hq.pow 2))).add ((num 744).mul ((hd.pow 2).mul (hp.pow 2)))).add (((num 888).mul ((hq.pow 2).mul (hx.pow 2))).add (((num 1800).mul ((hf.pow 2).mul (hx.pow 2))).add ((num 2300).mul (hf.mul (hx.pow 5)))))).add ((((num 9150).mul ((hd.pow 2).mul (hx.pow 4))).add (((((num 8480).neg).mul hd).mul (hf.mul (hx.pow 3))).add ((((num 920).neg).mul hf).mul (hx.mul hz)))).add (((((num 488).neg).mul hM).mul (hd.mul hx)).add ((((num 56).mul hM).mul (hx.mul (hY.pow 2))).add (((num 56).mul hf).mul ((hY.pow 2).mul (hx.pow 3))))))).add ((((((num 88).mul hM).mul (hY.mul hp)).add (((num 88).mul hT).mul (hY.mul hx))).add ((((num 108).mul hY).mul (hq.mul (hx.pow 4))).add ((((num 108).mul hz).mul ((hY.pow 2).mul (hx.pow 2))).add (((num 114).mul (hY.pow 2)).mul ((hd.pow 2).mul (hx.pow 2)))))).add (((((num 116).mul hd).mul (hz.mul (hY.pow 2))).add ((((num 208).mul hN).mul (hY.mul hd)).add (((num 208).mul hY).mul (hq.mul hz)))).add ((((num 272).mul hY).mul (hf.mul hr)).add ((((num 296).mul hN).mul (hY.mul (hx.pow 2))).add (((num 344).mul hY).mul (hr.mul (hx.pow 3))))))))).add ((((((((num 440).mul hN).mul (hp.mul hx)).add (((num 744).mul hY).mul (hq.mul (hd.pow 2)))).add ((((num 816).mul hf).mul (hp.mul hq)).add ((((num 832).mul hd).mul (hp.mul hr)).add (((num 880).mul hq).mul (hr.mul hx))))).add (((((num 1032).mul hp).mul (hq.mul (hx.pow 3))).add ((((num 1056).mul hf).mul (hx.mul (hp.pow 2))).add (((num 1184).mul hp).mul (hr.mul (hx.pow 2))))).add ((((num 1392).mul hd).mul ((hp.pow 2).mul (hx.pow 2))).add ((((num 2550).mul hd).mul (hz.mul (hx.pow 2))).add (((num 5820).mul hf).mul (hx.mul (hd.pow 2))))))).add (((((((num 540).neg).mul ha).mul (hee.mul (hw.mul (hx.pow 7)))).add ((((num 16).neg).mul hU).mul (ha.mul (hee.mul hw)))).add ((((num 368).mul hd).mul (hf.mul (hx.mul (hY.pow 2)))).add ((((num 372).mul hY).mul (hd.mul (hp.mul (hx.pow 3)))).add (((num 532).mul hY).mul (hp.mul (hx.mul hz)))))).add (((((num 872).mul hY).mul (hf.mul (hp.mul (hx.pow 2)))).add ((((num 936).mul hY).mul (hd.mul (hf.mul hp))).add (((num 1056).mul hY).mul (hf.mul (hq.mul hx))))).add ((((num 1096).mul hY).mul (hd.mul (hr.mul hx))).add ((((num 1212).mul hY).mul (hp.mul (hx.mul (hd.pow 2)))).add (((num 1392).mul hY).mul (hd.mul (hq.mul (hx.pow 2))))))))).add (((((((num 3288).mul hd).mul (hp.mul (hq.mul hx))).add ((((num 7200).neg).mul (ha.mul hee)).mul (hw.mul ((hd.pow 2).mul (hx.pow 3))))).add (((((num 2328).neg).mul (ha.mul hee)).mul (hf.mul (hw.mul (hx.pow 4)))).add (((((num 2208).neg).mul (ha.mul hee)).mul (hf.mul (hw.mul (hd.pow 2)))).add ((((num 1424).neg).mul (ha.mul hee)).mul (hw.mul (hx.mul (hf.pow 2))))))).add ((((((num 360).neg).mul (hM.mul ha)).mul (hee.mul (hw.mul (hx.pow 2)))).add ((((num 92).mul (hL.mul ha)).mul (hee.mul (hw.mul hx))).add (((num 348).mul (hM.mul ha)).mul (hd.mul (hee.mul hw))))).add ((((num 436).mul (hN.mul ha)).mul (hee.mul (hp.mul hw))).add ((((num 640).mul (ha.mul hee)).mul (hf.mul (hw.mul hz))).add (((num 760).mul (ha.mul hee)).mul (hq.mul (hr.mul hw))))))).add ((((((num 1056).mul (ha.mul hee)).mul (hw.mul (hz.mul (hx.pow 3)))).add ((((num 2056).mul (ha.mul hee)).mul (hf.mul (hw.mul (hp.pow 2)))).add (((num 2372).mul (ha.mul hee)).mul (hw.mul (hx.mul (hq.pow 2)))))).add ((((num 2700).mul (ha.mul hee)).mul (hw.mul ((hp.pow 2).mul (hx.pow 3)))).add ((((num 3510).mul (ha.mul hee)).mul (hw.mul (hx.mul (hd.pow 3)))).add (((num 3690).mul (ha.mul hd)).mul (hee.mul (hw.mul (hx.pow 5))))))).add ((((((num 2052).neg).mul (ha.mul hd)).mul ((hee.mul hw).mul (hx.mul hz))).add ((((num 3456).mul (ha.mul hee)).mul ((hp.mul hr).mul (hw.mul hx))).add (((num 5408).mul (ha.mul hd)).mul ((hee.mul hp).mul (hq.mul hw))))).add ((((num 6804).mul (ha.mul hd)).mul ((hee.mul hf).mul (hw.mul (hx.pow 2)))).add ((((num 7792).mul (ha.mul hee)).mul ((hp.mul hq).mul (hw.mul (hx.pow 2)))).add (((num 8484).mul (ha.mul hd)).mul ((hee.mul hw).mul (hx.mul (hp.pow 2)))))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form91P4 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (cU90 xY ν) xp (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) (cV90 xY ν) 0 xa xw xY = 0 := by
    rw [en]
    exact cancel91P4 _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(8*a*p^4*w*(y 12)-107*a*p^2*w*(y 12)-105*a*w*(y 12)/2-1368*p^2*(y 0)+60*p^2*(y 1)+52*p*(y 6)-80*p*(y 7)+4221*(y 0)-2506*(y 1)+644*(y 2)-60*(y 3))*nv)/4

end QSR.Integration.Ord.AxisField.Lower
