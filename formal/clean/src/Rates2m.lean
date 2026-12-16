import Data2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {A t w d j v L R : ResidueField O}

theorem rateP2m_spec (co : ConstantsIn O)
    (hA : Pair74 h O η 1 A (-4*A)) (ht : Pair74 h O η 1 t (2*t))
    (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0) (hj : Pair74 h O η 1 j 0)
    (hv : Pair74 h O η 1 v 0) (hL : Pair74 h O η 1 L 0) (hR : Pair74 h O η 1 R (-2*R)) :
    Pair74 h O η 1 (fixedP2m A t w d j v L R) (rateP2m A t w d j v L R) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have q := ((((negPair74 ((hA.times hA).num 6144)).add ((negPair74 ((hA.times ht).num 64)).add ((hA.times hw).num 4480))).add ((negPair74 ((hA.times hd).num 896)).add ((negPair74 ((ht.times ht).num 3)).add ((ht.times hw).num 120)))).add (((negPair74 ((ht.times hd).num 16)).add ((negPair74 ((hw.times hw).num 1088)).add ((hw.times hd).num 336))).add ((negPair74 ((hd.times hd).num 16)).add ((hL.num 32).add (hR.num 64)))))
  have z := divW1e q (num2g co 2) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at z
  unfold fixedP2m rateP2m
  convert z using 1 <;> ring

theorem rateO2m_spec (co : ConstantsIn O)
    (hA : Pair74 h O η 1 A (-4*A)) (ht : Pair74 h O η 1 t (2*t))
    (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0) (hj : Pair74 h O η 1 j 0)
    (hv : Pair74 h O η 1 v 0) (hL : Pair74 h O η 1 L 0) (hR : Pair74 h O η 1 R (-2*R)) :
    Pair74 h O η 1 (fixedO2m A t w d j v L R) (rateO2m A t w d j v L R) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have q := ((((negPair74 ((hA.times hA).num 1536)).add ((negPair74 ((hA.times ht).num 2832)).add ((hA.times hw).num 6720))).add (((negPair74 ((hA.times hd).num 1344)).add ((ht.times ht).num 3)).add ((negPair74 ((ht.times hw).num 450)).add (negPair74 ((ht.times hd).num 6))))).add (((((ht.times hj).num 96).add ((hw.times hw).num 5112)).add ((negPair74 ((hw.times hd).num 1080)).add (negPair74 ((hw.times hj).num 384)))).add ((((hd.times hj).num 96).add (hv.num 288)).add ((negPair74 (hL.num 96)).add (negPair74 (hR.num 768))))))
  have z := q
  simp only [Nat.cast_ofNat,Nat.cast_one] at z
  unfold fixedO2m rateO2m
  convert z using 1 <;> ring

theorem rateS2m_spec (co : ConstantsIn O)
    (hA : Pair74 h O η 1 A (-4*A)) (ht : Pair74 h O η 1 t (2*t))
    (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0) (hj : Pair74 h O η 1 j 0)
    (hv : Pair74 h O η 1 v 0) (hL : Pair74 h O η 1 L 0) (hR : Pair74 h O η 1 R (-2*R)) :
    Pair74 h O η 1 (fixedS2m A t w d j v L R) (rateS2m A t w d j v L R) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have q := (((((negPair74 ((hA.times hA).num 3072)).add ((hA.times ht).num 7776)).add ((negPair74 ((hA.times hw).num 9600)).add ((hA.times hd).num 1920))).add (((negPair74 ((ht.times ht).num 6)).add ((ht.times hw).num 1380)).add (((ht.times hd).num 12).add (negPair74 ((ht.times hj).num 192))))).add ((((negPair74 ((hw.times hw).num 12816)).add ((hw.times hd).num 2352)).add (((hw.times hj).num 1920).add ((hd.times hd).num 96))).add (((negPair74 ((hd.times hj).num 384)).add (negPair74 (hv.num 960))).add ((hL.num 384).add (hR.num 2304)))))
  have z := q
  simp only [Nat.cast_ofNat,Nat.cast_one] at z
  unfold fixedS2m rateS2m
  convert z using 1 <;> ring


end QSR.Integration.Ord.AxisField.Lower
