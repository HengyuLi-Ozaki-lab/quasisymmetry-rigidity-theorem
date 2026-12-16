import Cancel92
import Variation91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000

theorem linear92H0 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xp xq xr xee xa xw xY xZ xR ν : F} {y : Fin 13 → ResidueField O} {p a w R : ResidueField O}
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
    (hZ : Variation91 O σ xZ xZ (0) (0))
    (hR : Variation91 O σ xR xR (R) (0))
    (shift : form92H0 1 xd xf xz xp xq xr xee xa xw xY xZ xR = xee*Z)
    (low : Reduces O Z 0) : -23*a*p*w*(y 12)/2-9*p*(y 0)+2*p*(y 1)-8*(y 6)-2*(y 7) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := ((((((((num 84).neg).mul (hq.mul (hx.pow 2))).add (((num 36).neg).mul (hp.mul (hx.pow 3)))).add ((((num 24).neg).mul (hd.mul hq)).add (((num 24).neg).mul (hr.mul hx)))).add ((((num 12).mul (hY.mul (hd.pow 2))).add ((num 24).mul (hY.mul hz))).add (((num 24).mul (hf.mul hp)).add ((num 24).mul ((hY.pow 3).mul (hx.pow 2)))))).add (((((num 40).mul (hZ.mul (hd.pow 2))).add ((num 40).mul (hZ.mul (hp.pow 2)))).add (((num 48).mul (hY.mul (hp.pow 2))).add ((num 48).mul (hd.mul (hY.pow 3))))).add ((((num 48).mul (hq.mul (hY.pow 2))).add ((num 50).mul (hZ.mul (hx.pow 4)))).add (((num 78).mul (hY.mul (hx.pow 4))).add (((((num 276).neg).mul hY).mul (hd.mul (hx.pow 2))).add ((((num 180).neg).mul hd).mul (hp.mul hx))))))).add ((((((((num 140).neg).mul hZ).mul (hd.mul (hx.pow 2))).add ((((num 15).neg).mul hR).mul (hee.mul (hx.pow 4)))).add (((((num 12).neg).mul hR).mul (hee.mul (hd.pow 2))).add ((((num 12).neg).mul hR).mul (hee.mul (hp.pow 2))))).add (((((num 20).mul hZ).mul ((hY.pow 2).mul (hx.pow 2))).add (((num 24).mul hY).mul (hf.mul hx))).add ((((num 40).mul hY).mul (hZ.mul hq)).add (((num 40).mul hZ).mul (hd.mul (hY.pow 2)))))).add ((((((num 40).mul hZ).mul (hf.mul hx)).add (((num 144).mul hp).mul (hx.mul (hY.pow 2)))).add (((((num 12).neg).mul hR).mul (hee.mul (hf.mul hx))).add (((num 42).mul hR).mul (hd.mul (hee.mul (hx.pow 2)))))).add (((((num 48).mul ha).mul (hee.mul (hr.mul hw))).add (((num 120).mul hY).mul (hZ.mul (hp.mul hx)))).add ((((num 144).mul (ha.mul hd)).mul (hee.mul (hp.mul hw))).add ((((num 234).mul (ha.mul hee)).mul (hp.mul (hw.mul (hx.pow 2)))).add (((num 252).mul (ha.mul hee)).mul (hq.mul (hw.mul hx)))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form92H0 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) xp (cq90 xY ν) (cr90 xY ν) 0 xa xw xY xZ xR = 0 := by
    rw [en]
    exact cancel92H0 _ _ _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(-24*a*p*w*(y 12))*nv)/12

theorem linear92H1 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xM xp xq xr xN xee xa xw xY xZ xR ν : F} {y : Fin 13 → ResidueField O} {p a w R : ResidueField O}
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
    (hZ : Variation91 O σ xZ xZ (0) (0))
    (hR : Variation91 O σ xR xR (R) (0))
    (shift : form92H1 1 xd xf xz xM xp xq xr xN xee xa xw xY xZ xR = xee*Z)
    (low : Reduces O Z 0) : 37*a*p*w*(y 12)/2+18*p*(y 0)-12*p*(y 1)+4*p*(y 2)-18*(y 6)-10*(y 7)-2*(y 8) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := (((((((num 48).mul (hp.pow 3)).add ((((num 168).neg).mul (hp.mul (hd.pow 2))).add (((num 96).neg).mul (hr.mul (hx.pow 2))))).add (((((num 78).neg).mul (hY.mul (hx.pow 5))).add (((num 50).neg).mul (hZ.mul (hx.pow 5)))).add ((((num 48).neg).mul (hd.mul hr)).add (((num 36).neg).mul (hq.mul (hx.pow 3)))))).add (((((num 24).neg).mul (hN.mul hx)).add (((num 24).mul (hM.mul hY)).add ((num 48).mul (hf.mul (hY.pow 3))))).add ((((num 48).mul (hp.mul hz)).add ((num 48).mul (hr.mul (hY.pow 2)))).add (((num 48).mul ((hY.pow 3).mul (hx.pow 3))).add ((num 96).mul (hp.mul (hx.pow 4))))))).add (((((((num 552).neg).mul hY).mul (hx.mul (hd.pow 2))).add (((((num 384).neg).mul hd).mul (hp.mul (hx.pow 2))).add ((((num 360).neg).mul hd).mul (hq.mul hx)))).add ((((((num 280).neg).mul hZ).mul (hx.mul (hd.pow 2))).add ((((num 276).neg).mul hY).mul (hf.mul (hx.pow 2)))).add (((((num 144).neg).mul hf).mul (hp.mul hx)).add ((((num 140).neg).mul hZ).mul (hf.mul (hx.pow 2)))))).add (((((num 30).mul hR).mul (hee.mul (hx.pow 5))).add ((((num 36).mul hY).mul (hx.mul hz)).add (((num 40).mul hY).mul (hZ.mul hr)))).add (((((num 40).mul hZ).mul (hf.mul (hY.pow 2))).add (((num 40).mul hZ).mul (hx.mul hz))).add ((((num 40).mul hZ).mul ((hY.pow 2).mul (hx.pow 3))).add (((num 48).mul hY).mul (hd.mul hf))))))).add (((((((num 120).mul hZ).mul (hd.mul hf)).add ((((num 120).mul hZ).mul (hp.mul hq)).add (((num 168).mul hd).mul (hx.mul (hY.pow 3))))).add (((((num 192).mul hY).mul (hp.mul hq)).add (((num 240).mul hZ).mul (hx.mul (hp.pow 2)))).add ((((num 270).mul hZ).mul (hd.mul (hx.pow 3))).add (((num 288).mul hd).mul (hp.mul (hY.pow 2)))))).add (((((num 288).mul hq).mul (hx.mul (hY.pow 2))).add ((((num 432).mul hY).mul (hx.mul (hp.pow 2))).add (((num 432).mul hp).mul ((hY.pow 2).mul (hx.pow 2))))).add (((((num 450).mul hY).mul (hd.mul (hx.pow 3))).add ((((num 123).neg).mul hR).mul (hd.mul (hee.mul (hx.pow 3))))).add (((((num 60).neg).mul hR).mul (hee.mul (hx.mul (hp.pow 2)))).add ((((num 36).neg).mul hR).mul (hd.mul (hee.mul hf))))))).add (((((((num 36).neg).mul hR).mul (hee.mul (hp.mul hq))).add (((((num 12).neg).mul hR).mul (hee.mul (hx.mul hz))).add (((num 48).mul hN).mul (ha.mul (hee.mul hw))))).add (((((num 54).mul hR).mul (hee.mul (hf.mul (hx.pow 2)))).add (((num 96).mul hR).mul (hee.mul (hx.mul (hd.pow 2))))).add ((((num 140).mul hZ).mul (hd.mul (hx.mul (hY.pow 2)))).add (((num 200).mul hY).mul (hZ.mul (hd.mul hp)))))).add ((((((num 240).mul hY).mul (hZ.mul (hq.mul hx))).add (((num 340).mul hY).mul (hZ.mul (hp.mul (hx.pow 2))))).add (((((num 192).neg).mul (ha.mul hee)).mul (hp.mul (hw.mul (hx.pow 3)))).add (((num 36).mul (ha.mul hee)).mul (hf.mul (hp.mul hw))))).add (((((num 300).mul (ha.mul hee)).mul (hr.mul (hw.mul hx))).add (((num 360).mul (ha.mul hee)).mul (hq.mul (hw.mul (hx.pow 2))))).add ((((num 396).mul (ha.mul hd)).mul (hee.mul (hq.mul hw))).add (((num 1014).mul (ha.mul hd)).mul ((hee.mul hp).mul (hw.mul hx)))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form92H1 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) xp (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) 0 xa xw xY xZ xR = 0 := by
    rw [en]
    exact cancel92H1 _ _ _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(192*a*p*w*(y 12)+24*p*(y 0))*nv)/12

theorem linear92H2 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xM xL xp xq xr xN xT xee xa xw xY xZ xR ν : F} {y : Fin 13 → ResidueField O} {p a w R : ResidueField O}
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
    (hZ : Variation91 O σ xZ xZ (0) (0))
    (hR : Variation91 O σ xR xR (R) (0))
    (shift : form92H2 1 xd xf xz xM xL xp xq xr xN xT xee xa xw xY xZ xR = xee*Z)
    (low : Reduces O Z 0) : -147*a*p*w*(y 12)/4-55*p*(y 0)/2+27*p*(y 1)-19*p*(y 2)+6*p*(y 3)+5*(y 6)-26*(y 7)-12*(y 8)-2*(y 9) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := (((((((((num 552).neg).mul (hY.mul (hd.pow 3))).add ((((num 528).neg).mul (hq.mul (hd.pow 2))).add (((num 280).neg).mul (hZ.mul (hd.pow 3))))).add ((((num 174).neg).mul (hp.mul (hx.pow 5))).add ((((num 108).neg).mul (hN.mul (hx.pow 2))).add (((num 72).neg).mul (hN.mul hd))))).add (((((num 48).neg).mul (hf.mul hr)).add ((((num 36).neg).mul (hr.mul (hx.pow 3))).add (((num 24).neg).mul (hT.mul hx)))).add (((num 24).mul (hL.mul hY)).add (((num 48).mul (hN.mul (hY.pow 2))).add ((num 48).mul (hY.mul (hf.pow 2))))))).add (((((num 48).mul (hq.mul hz)).add (((num 48).mul (hz.mul (hY.pow 3))).add ((num 72).mul (hM.mul hp)))).add (((num 72).mul ((hY.pow 3).mul (hx.pow 4))).add (((num 75).mul (hZ.mul (hx.pow 6))).add ((num 114).mul (hq.mul (hx.pow 4)))))).add ((((num 117).mul (hY.mul (hx.pow 6))).add (((num 120).mul (hZ.mul (hf.pow 2))).add ((num 120).mul (hZ.mul (hq.pow 2))))).add ((((num 168).mul ((hY.pow 3).mul (hd.pow 2))).add ((num 192).mul (hY.mul (hq.pow 2)))).add (((num 336).mul (hq.mul (hp.pow 2))).add ((num 576).mul (hx.mul (hp.pow 3)))))))).add ((((((((num 1320).neg).mul hp).mul (hx.mul (hd.pow 2))).add (((((num 840).neg).mul hY).mul (hd.mul (hx.pow 4))).add ((((num 660).neg).mul hf).mul (hp.mul (hx.pow 2))))).add (((((num 576).neg).mul hd).mul (hr.mul hx)).add (((((num 520).neg).mul hZ).mul (hd.mul (hx.pow 4))).add ((((num 504).neg).mul hf).mul (hq.mul hx))))).add ((((((num 492).neg).mul hd).mul (hq.mul (hx.pow 2))).add (((((num 432).neg).mul hd).mul (hf.mul hp)).add ((((num 276).neg).mul hY).mul (hz.mul (hx.pow 2))))).add ((((((num 140).neg).mul hZ).mul (hz.mul (hx.pow 2))).add ((((num 84).neg).mul hp).mul (hx.mul hz))).add (((((num 75).neg).mul hR).mul (hee.mul (hx.pow 6))).add ((((num 36).neg).mul hR).mul (hee.mul (hf.pow 2))))))).add (((((((num 36).neg).mul hR).mul (hee.mul (hq.pow 2))).add ((((num 40).mul hM).mul (hZ.mul hx)).add (((num 40).mul hN).mul (hY.mul hZ)))).add ((((num 40).mul hZ).mul (hz.mul (hY.pow 2))).add ((((num 48).mul hM).mul (hY.mul hx)).add (((num 60).mul hZ).mul ((hY.pow 2).mul (hx.pow 4)))))).add (((((num 84).mul hY).mul (hd.mul hz)).add ((((num 96).mul hR).mul (hee.mul (hd.pow 3))).add (((num 140).mul hZ).mul ((hY.pow 2).mul (hd.pow 2))))).add (((((num 160).mul hZ).mul (hd.mul hz)).add (((num 160).mul hZ).mul (hp.mul hr))).add ((((num 288).mul hY).mul (hp.mul hr)).add (((num 288).mul hf).mul (hx.mul (hY.pow 3))))))))).add ((((((((num 340).mul hZ).mul (hf.mul (hx.pow 3))).add ((((num 432).mul hf).mul (hp.mul (hY.pow 2))).add (((num 432).mul hr).mul (hx.mul (hY.pow 2))))).add ((((num 440).mul hZ).mul (hd.mul (hp.pow 2))).add ((((num 480).mul hd).mul ((hY.pow 3).mul (hx.pow 2))).add (((num 576).mul hd).mul (hq.mul (hY.pow 2)))))).add (((((num 588).mul hY).mul (hf.mul (hx.pow 3))).add ((((num 940).mul hZ).mul ((hp.pow 2).mul (hx.pow 2))).add (((num 950).mul hZ).mul ((hd.pow 2).mul (hx.pow 2))))).add (((((num 1008).mul hY).mul (hd.mul (hp.pow 2))).add (((num 1008).mul hp).mul ((hY.pow 2).mul (hx.pow 3)))).add ((((num 1026).mul hd).mul (hp.mul (hx.pow 3))).add (((num 1152).mul hq).mul ((hY.pow 2).mul (hx.pow 2))))))).add ((((((num 1626).mul hY).mul ((hd.pow 2).mul (hx.pow 2))).add ((((num 1944).mul hY).mul ((hp.pow 2).mul (hx.pow 2))).add ((((num 1656).neg).mul hY).mul (hd.mul (hf.mul hx))))).add (((((num 840).neg).mul hZ).mul (hd.mul (hf.mul hx))).add (((((num 513).neg).mul hR).mul (hee.mul ((hd.pow 2).mul (hx.pow 2)))).add ((((num 204).neg).mul hR).mul (hee.mul (hf.mul (hx.pow 3))))))).add ((((((num 156).neg).mul hR).mul (hee.mul ((hp.pow 2).mul (hx.pow 2)))).add (((((num 120).neg).mul hR).mul (hd.mul (hee.mul (hp.pow 2)))).add ((((num 48).neg).mul hR).mul (hd.mul (hee.mul hz))))).add ((((((num 48).neg).mul hR).mul (hee.mul (hp.mul hr))).add ((((num 12).neg).mul hM).mul (hR.mul (hee.mul hx)))).add ((((num 48).mul hT).mul (ha.mul (hee.mul hw))).add (((num 66).mul hR).mul (hee.mul (hz.mul (hx.pow 2))))))))).add (((((((num 240).mul hZ).mul (hf.mul (hx.mul (hY.pow 2)))).add ((((num 280).mul hY).mul (hZ.mul (hf.mul hp))).add (((num 360).mul hY).mul (hZ.mul (hr.mul hx))))).add ((((num 396).mul hR).mul (hd.mul (hee.mul (hx.pow 4)))).add ((((num 400).mul hZ).mul (hd.mul ((hY.pow 2).mul (hx.pow 2)))).add (((num 440).mul hY).mul (hZ.mul (hd.mul hq)))))).add (((((num 760).mul hY).mul (hZ.mul (hp.mul (hx.pow 3)))).add ((((num 940).mul hY).mul (hZ.mul (hq.mul (hx.pow 2)))).add (((num 1080).mul hZ).mul (hp.mul (hq.mul hx))))).add (((((num 1148).mul ha).mul (hee.mul (hw.mul (hp.pow 3)))).add (((num 2016).mul hY).mul (hp.mul (hq.mul hx)))).add ((((num 2088).mul hd).mul (hp.mul (hx.mul (hY.pow 2)))).add ((((num 252).neg).mul (hR.mul hee)).mul (hp.mul (hq.mul hx))))))).add (((((((num 192).neg).mul (ha.mul hee)).mul (hq.mul (hw.mul (hx.pow 3)))).add (((((num 24).neg).mul (ha.mul hee)).mul (hp.mul (hw.mul hz))).add (((num 336).mul (hR.mul hd)).mul (hee.mul (hf.mul hx))))).add ((((num 348).mul (hN.mul ha)).mul (hee.mul (hw.mul hx))).add ((((num 432).mul (ha.mul hee)).mul (hf.mul (hq.mul hw))).add (((num 448).mul (ha.mul hee)).mul (hp.mul (hw.mul (hx.pow 4))))))).add (((((num 510).mul (ha.mul hee)).mul (hr.mul (hw.mul (hx.pow 2)))).add ((((num 696).mul (ha.mul hd)).mul (hee.mul (hr.mul hw))).add (((num 1460).mul (hY.mul hZ)).mul (hd.mul (hp.mul hx))))).add (((((num 1592).mul (ha.mul hee)).mul (hp.mul (hw.mul (hd.pow 2)))).add ((((num 1984).neg).mul (ha.mul hd)).mul ((hee.mul hp).mul (hw.mul (hx.pow 2))))).add ((((num 1580).mul (ha.mul hee)).mul ((hf.mul hp).mul (hw.mul hx))).add (((num 1932).mul (ha.mul hd)).mul ((hee.mul hq).mul (hw.mul hx))))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form92H2 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) xp (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) 0 xa xw xY xZ xR = 0 := by
    rw [en]
    exact cancel92H2 _ _ _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(24*a*p^3*w*(y 12)-315*a*p*w*(y 12)-36*p*(y 0)+24*p*(y 1)+444*(y 6)+24*(y 7))*nv)/12

theorem linear92H3 {F : Type} [Field F] [CharZero F] {O : ValuationSubring F}
    [CharZero (ResidueField O)]
    {σ Z xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY xZ xR ν : F} {y : Fin 13 → ResidueField O} {p a w R : ResidueField O}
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
    (hZ : Variation91 O σ xZ xZ (0) (0))
    (hR : Variation91 O σ xR xR (R) (0))
    (shift : form92H3 1 xd xf xz xM xL xU xp xq xr xN xT xV xee xa xw xY xZ xR = xee*Z)
    (low : Reduces O Z 0) : 157*a*p*w*(y 12)/4+229*p*(y 0)/2-42*p*(y 1)+45*p*(y 2)-30*p*(y 3)+8*p*(y 4)-2*(y 10)-19*(y 6)/2+12*(y 7)-35*(y 8)-14*(y 9) = 0 := by
  have hx := Variation91.fixed σ (Reduces.one O)
  have num := Variation91.num O σ
  have h := ((((((((((num 1872).neg).mul (hp.mul (hd.pow 3))).add (((num 1104).neg).mul (hr.mul (hd.pow 2)))).add ((((num 384).neg).mul (hp.mul (hf.pow 2))).add ((((num 288).neg).mul (hq.mul (hx.pow 5))).add (((num 234).neg).mul (hY.mul (hx.pow 7)))))).add (((((num 150).neg).mul (hZ.mul (hx.pow 7))).add (((num 120).neg).mul (hN.mul hf))).add ((((num 120).neg).mul (hT.mul (hx.pow 2))).add ((((num 96).neg).mul (hT.mul hd)).add (((num 36).neg).mul (hN.mul (hx.pow 3))))))).add ((((((num 24).neg).mul (hV.mul hx)).add ((num 24).mul (hU.mul hY))).add (((num 48).mul (hM.mul (hY.pow 3))).add (((num 48).mul (hT.mul (hY.pow 2))).add ((num 72).mul ((hY.pow 3).mul (hx.pow 5)))))).add ((((num 96).mul (hL.mul hp)).add ((num 120).mul (hM.mul hq))).add (((num 132).mul (hr.mul (hx.pow 4))).add (((num 378).mul (hp.mul (hx.pow 6))).add ((num 624).mul (hr.mul (hp.pow 2)))))))).add ((((((num 864).mul (hp.mul (hq.pow 2))).add ((num 1584).mul (hd.mul (hp.pow 3)))).add (((num 3384).mul ((hp.pow 3).mul (hx.pow 2))).add (((((num 4986).neg).mul hY).mul ((hd.pow 2).mul (hx.pow 3))).add ((((num 3312).neg).mul hY).mul (hf.mul (hd.pow 2)))))).add ((((((num 3030).neg).mul hZ).mul ((hd.pow 2).mul (hx.pow 3))).add ((((num 2736).neg).mul hd).mul (hp.mul (hx.pow 4)))).add (((((num 2304).neg).mul hq).mul (hx.mul (hd.pow 2))).add (((((num 1992).neg).mul hd).mul (hf.mul hq)).add ((((num 1680).neg).mul hZ).mul (hf.mul (hd.pow 2))))))).add (((((((num 1656).neg).mul hY).mul (hx.mul (hf.pow 2))).add ((((num 1428).neg).mul hY).mul (hf.mul (hx.pow 4)))).add (((((num 1152).neg).mul hf).mul (hq.mul (hx.pow 2))).add (((((num 1104).neg).mul hf).mul (hr.mul hx)).add ((((num 936).neg).mul hp).mul (hz.mul (hx.pow 2)))))).add ((((((num 860).neg).mul hZ).mul (hf.mul (hx.pow 4))).add ((((num 840).neg).mul hZ).mul (hx.mul (hf.pow 2)))).add (((((num 828).neg).mul hN).mul (hd.mul hx)).add (((((num 600).neg).mul hd).mul (hr.mul (hx.pow 2))).add ((((num 564).neg).mul hq).mul (hx.mul hz)))))))).add (((((((((num 432).neg).mul hd).mul (hp.mul hz)).add ((((num 276).neg).mul hM).mul (hY.mul (hx.pow 2)))).add (((((num 140).neg).mul hM).mul (hZ.mul (hx.pow 2))).add ((((num 40).mul hL).mul (hZ.mul hx)).add (((num 40).mul hM).mul (hZ.mul (hY.pow 2)))))).add (((((num 40).mul hT).mul (hY.mul hZ)).add (((num 60).mul hL).mul (hY.mul hx))).add ((((num 60).mul hZ).mul ((hY.pow 2).mul (hx.pow 5))).add ((((num 132).mul hM).mul (hY.mul hd)).add (((num 180).mul hY).mul (hf.mul hz)))))).add ((((((num 200).mul hM).mul (hZ.mul hd)).add (((num 200).mul hN).mul (hZ.mul hp))).add ((((num 225).mul hR).mul (hee.mul (hx.pow 7))).add ((((num 384).mul hN).mul (hY.mul hp)).add (((num 400).mul hZ).mul (hf.mul hz))))).add (((((num 400).mul hZ).mul (hq.mul hr)).add (((num 408).mul hx).mul (hz.mul (hY.pow 3)))).add ((((num 410).mul hZ).mul (hz.mul (hx.pow 3))).add ((((num 576).mul hN).mul (hx.mul (hY.pow 2))).add (((num 576).mul hp).mul (hz.mul (hY.pow 2)))))))).add (((((((num 624).mul hd).mul (hf.mul (hY.pow 3))).add (((num 672).mul hY).mul (hq.mul hr))).add ((((num 720).mul hZ).mul (hf.mul (hp.pow 2))).add ((((num 726).mul hY).mul (hz.mul (hx.pow 3))).add (((num 1008).mul hd).mul (hr.mul (hY.pow 2)))))).add (((((num 1008).mul hd).mul ((hY.pow 3).mul (hx.pow 3))).add (((num 1008).mul hf).mul (hq.mul (hY.pow 2)))).add ((((num 1056).mul hf).mul ((hY.pow 3).mul (hx.pow 2))).add ((((num 1230).mul hZ).mul (hd.mul (hx.pow 5))).add (((num 1296).mul hx).mul ((hY.pow 3).mul (hd.pow 2))))))).add ((((((num 1440).mul hZ).mul (hx.mul (hq.pow 2))).add (((num 1728).mul hd).mul (hq.mul (hx.pow 3)))).add ((((num 1728).mul hp).mul ((hY.pow 2).mul (hx.pow 4))).add ((((num 1872).mul hY).mul (hf.mul (hp.pow 2))).add (((num 1944).mul hf).mul (hp.mul (hx.pow 3)))))).add (((((num 1962).mul hY).mul (hd.mul (hx.pow 5))).add (((num 2040).mul hZ).mul (hx.mul (hd.pow 3)))).add ((((num 2232).mul hr).mul ((hY.pow 2).mul (hx.pow 2))).add ((((num 2592).mul hY).mul (hx.mul (hq.pow 2))).add (((num 2592).mul hp).mul ((hY.pow 2).mul (hd.pow 2)))))))))).add (((((((((num 2640).mul hZ).mul ((hp.pow 2).mul (hx.pow 3))).add (((num 3312).mul hq).mul ((hY.pow 2).mul (hx.pow 3)))).add ((((num 3528).mul hY).mul (hx.mul (hd.pow 3))).add ((((num 4752).mul hq).mul (hx.mul (hp.pow 2))).add (((num 5364).mul hp).mul ((hd.pow 2).mul (hx.pow 2)))))).add (((((num 5904).mul hY).mul ((hp.pow 2).mul (hx.pow 3))).add ((((num 5616).neg).mul hd).mul (hf.mul (hp.mul hx)))).add (((((num 2208).neg).mul hY).mul (hd.mul (hx.mul hz))).add (((((num 1440).neg).mul hR).mul (hd.mul (hee.mul (hx.pow 5)))).add ((((num 1170).neg).mul hR).mul (hee.mul (hx.mul (hd.pow 3)))))))).add (((((((num 1120).neg).mul hZ).mul (hd.mul (hx.mul hz))).add ((((num 324).neg).mul hR).mul (hee.mul (hx.mul (hq.pow 2))))).add (((((num 303).neg).mul hR).mul (hee.mul (hz.mul (hx.pow 3)))).add (((((num 234).neg).mul hR).mul (hee.mul ((hp.pow 2).mul (hx.pow 3)))).add ((((num 204).neg).mul hR).mul (hee.mul (hf.mul (hp.pow 2))))))).add ((((((num 120).neg).mul hR).mul (hee.mul (hf.mul hz))).add ((((num 120).neg).mul hR).mul (hee.mul (hq.mul hr)))).add (((((num 60).neg).mul hM).mul (hR.mul (hd.mul hee))).add (((((num 60).neg).mul hN).mul (hR.mul (hee.mul hp))).add ((((num 12).neg).mul hL).mul (hR.mul (hee.mul hx)))))))).add (((((((num 48).mul hV).mul (ha.mul (hee.mul hw))).add (((num 78).mul hM).mul (hR.mul (hee.mul (hx.pow 2))))).add ((((num 340).mul hZ).mul (hx.mul (hz.mul (hY.pow 2)))).add ((((num 360).mul hY).mul (hZ.mul (hp.mul hz))).add (((num 372).mul hR).mul (hee.mul (hx.mul (hf.pow 2))))))).add (((((num 480).mul hN).mul (hY.mul (hZ.mul hx))).add (((num 520).mul hZ).mul (hd.mul (hf.mul (hY.pow 2))))).add ((((num 624).mul hR).mul (hee.mul (hf.mul (hd.pow 2)))).add ((((num 720).mul hY).mul (hZ.mul (hf.mul hq))).add (((num 800).mul hY).mul (hZ.mul (hd.mul hr))))))).add ((((((num 804).mul hR).mul (hee.mul (hf.mul (hx.pow 4)))).add (((num 840).mul hZ).mul (hd.mul ((hY.pow 2).mul (hx.pow 3))))).add ((((num 880).mul hZ).mul (hf.mul ((hY.pow 2).mul (hx.pow 2)))).add ((((num 1080).mul hZ).mul (hx.mul ((hY.pow 2).mul (hd.pow 2)))).add (((num 1260).mul hY).mul (hZ.mul (hp.mul (hx.pow 4))))))).add (((((num 1740).mul hY).mul (hZ.mul (hp.mul (hd.pow 2)))).add (((num 1840).mul hY).mul (hZ.mul (hr.mul (hx.pow 2))))).add ((((num 1920).mul hZ).mul (hp.mul (hr.mul hx))).add ((((num 2400).mul hZ).mul (hd.mul (hp.mul hq))).add (((num 2610).mul hR).mul (hee.mul ((hd.pow 2).mul (hx.pow 3)))))))))).add ((((((((num 2640).mul hY).mul (hZ.mul (hq.mul (hx.pow 3)))).add (((num 3340).mul hZ).mul (hd.mul (hf.mul (hx.pow 2))))).add ((((num 3744).mul hY).mul (hp.mul (hr.mul hx))).add ((((num 4032).mul hf).mul (hp.mul (hx.mul (hY.pow 2)))).add (((num 4440).mul hZ).mul (hd.mul (hx.mul (hp.pow 2))))))).add (((((num 5184).mul hY).mul (hd.mul (hp.mul hq))).add (((num 5520).mul hZ).mul (hp.mul (hq.mul (hx.pow 2))))).add ((((num 5832).mul hd).mul (hq.mul (hx.mul (hY.pow 2)))).add ((((num 5844).mul hY).mul (hd.mul (hf.mul (hx.pow 2)))).add (((num 8640).mul hd).mul (hp.mul ((hY.pow 2).mul (hx.pow 2)))))))).add ((((((num 10584).mul hY).mul (hd.mul (hx.mul (hp.pow 2)))).add (((num 11232).mul hY).mul (hp.mul (hq.mul (hx.pow 2))))).add (((((num 2142).neg).mul (hR.mul hd)).mul (hee.mul (hf.mul (hx.pow 2)))).add (((((num 1056).neg).mul (ha.mul hee)).mul (hp.mul (hw.mul (hx.pow 5)))).add ((((num 846).neg).mul (hR.mul hee)).mul (hp.mul (hq.mul (hx.pow 2))))))).add ((((((num 774).neg).mul (hR.mul hd)).mul (hee.mul (hx.mul (hp.pow 2)))).add ((((num 612).neg).mul (hR.mul hd)).mul (hee.mul (hp.mul hq)))).add (((((num 432).neg).mul (hR.mul hee)).mul (hp.mul (hr.mul hx))).add (((((num 192).neg).mul (ha.mul hee)).mul (hr.mul (hw.mul (hx.pow 3)))).add ((((num 36).neg).mul (hM.mul ha)).mul (hee.mul (hp.mul hw)))))))).add (((((((num 396).mul (hT.mul ha)).mul (hee.mul (hw.mul hx))).add (((num 408).mul (ha.mul hee)).mul (hq.mul (hw.mul hz)))).add ((((num 516).mul (hR.mul hd)).mul (hee.mul (hx.mul hz))).add ((((num 544).mul (ha.mul hee)).mul (hq.mul (hw.mul (hx.pow 4)))).add (((num 684).mul (hN.mul ha)).mul (hee.mul (hw.mul (hx.pow 2))))))).add (((((num 1044).mul (hN.mul ha)).mul (hd.mul (hee.mul hw))).add (((num 1128).mul (ha.mul hee)).mul (hf.mul (hr.mul hw)))).add ((((num 2640).mul (hY.mul hZ)).mul (hf.mul (hp.mul hx))).add ((((num 3524).mul (ha.mul hee)).mul (hq.mul (hw.mul (hd.pow 2)))).add (((num 4440).mul (hY.mul hZ)).mul (hd.mul (hq.mul hx))))))).add ((((((num 6000).mul (hY.mul hZ)).mul (hd.mul (hp.mul (hx.pow 2)))).add (((num 7880).mul (ha.mul hee)).mul (hq.mul (hw.mul (hp.pow 2))))).add ((((num 15768).mul (ha.mul hee)).mul (hw.mul (hx.mul (hp.pow 3)))).add (((((num 8448).neg).mul (ha.mul hee)).mul ((hp.mul hw).mul (hx.mul (hd.pow 2)))).add ((((num 4224).neg).mul (ha.mul hee)).mul ((hf.mul hp).mul (hw.mul (hx.pow 2))))))).add ((((((num 2560).neg).mul (ha.mul hd)).mul ((hee.mul hq).mul (hw.mul (hx.pow 2)))).add ((((num 2238).mul (ha.mul hee)).mul ((hp.mul hw).mul (hx.mul hz))).add (((num 3300).mul (ha.mul hd)).mul ((hee.mul hr).mul (hw.mul hx))))).add ((((num 3728).mul (ha.mul hee)).mul ((hf.mul hq).mul (hw.mul hx))).add ((((num 6336).mul (ha.mul hd)).mul ((hee.mul hp).mul (hw.mul (hx.pow 3)))).add (((num 6804).mul (ha.mul hd)).mul ((hee.mul hf).mul (hp.mul hw)))))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  have ce : form92H3 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (cU90 xY ν) xp (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) (cV90 xY ν) 0 xa xw xY xZ xR = 0 := by
    rw [en]
    exact cancel92H3 _ _ _ _ _ _
  have rate := hee.slope
  rw [sub_zero] at rate
  have q := h.vanish ce shift low rate
  linear_combination (q-(-768*a*p^3*w*(y 12)+441*a*p*w*(y 12)-48*p^3*(y 0)+60*p^2*(y 6)+870*p*(y 0)+36*p*(y 1)+486*(y 6)+864*(y 7)+60*(y 8))*nv)/12

end QSR.Integration.Ord.AxisField.Lower
