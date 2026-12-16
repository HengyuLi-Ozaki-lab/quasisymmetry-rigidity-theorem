import JointCases146
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 550000000
set_option maxRecDepth 200000

noncomputable def third2iD {F : Type} [CommRing F] (p t m e : F) : F :=
    -38*t^3*e
    +40*t^3*m
    +64*t^3*p
    +52*t^3
    +4*t^2*e^3
    +12*t^2*e^2*m
    -14*t^2*e^2*p
    -104*t^2*e^2
    -54*t^2*e*m^2
    +15*t^2*e*m*p
    +192*t^2*e*m
    +146*t^2*e*p^2
    +560*t^2*e*p
    +316*t^2*e
    +40*t^2*m^3
    -16*t^2*m^2*p
    -62*t^2*m^2
    -176*t^2*m*p^2
    -368*t^2*m*p
    -226*t^2*m
    -120*t^2*p^3
    -448*t^2*p^2
    -584*t^2*p
    -132*t^2
    -8*t*e^4*p
    +60*t*e^3*m*p
    -8*t*e^3*m
    +100*t*e^3*p^2
    -40*t*e^3*p
    -80*t*e^3
    -164*t*e^2*m^2*p
    +56*t*e^2*m^2
    -402*t*e^2*m*p^2
    +112*t*e^2*m*p
    +64*t*e^2*m
    -218*t*e^2*p^3
    +104*t*e^2*p^2
    +904*t*e^2*p
    +496*t*e^2
    +192*t*e*m^3*p
    -130*t*e*m^3
    +492*t*e*m^2*p^2
    -160*t*e*m^2*p
    +336*t*e*m^2
    +361*t*e*m*p^3
    -232*t*e*m*p^2
    -852*t*e*m*p
    -960*t*e*m
    +60*t*e*p^4
    -812*t*e*p^3
    -1760*t*e*p^2
    -2824*t*e*p
    -672*t*e
    -80*t*m^4*p
    +100*t*m^4
    -176*t*m^3*p^2
    +40*t*m^3*p
    -454*t*m^3
    -120*t*m^2*p^3
    +30*t*m^2*p^2
    +62*t*m^2*p
    +672*t*m^2
    +502*t*m*p^3
    +1030*t*m*p^2
    +1544*t*m*p
    +288*t*m
    +120*t*p^4
    +672*t*p^3
    +984*t*p^2
    +456*t*p
    +48*t
    +16*e^4*p^2
    +32*e^4*p
    -112*e^3*m*p^2
    -208*e^3*m*p
    +32*e^3*m
    -216*e^3*p^3
    -192*e^3*p^2
    +32*e^3*p
    +256*e^3
    +324*e^2*m^2*p^2
    +304*e^2*m^2*p
    +176*e^2*m^2
    +824*e^2*m*p^3
    -136*e^2*m*p^2
    +1008*e^2*m*p
    -1216*e^2*m
    +460*e^2*p^4
    -648*e^2*p^3
    -208*e^2*p^2
    -2496*e^2*p
    -576*e^2
    -332*e*m^3*p^2
    +52*e*m^3*p
    -296*e*m^3
    -790*e*m^2*p^3
    +492*e*m^2*p^2
    -1936*e*m^2*p
    +800*e*m^2
    -446*e*m*p^4
    +804*e*m*p^3
    -64*e*m*p^2
    +2784*e*m*p
    +960*e*m
    +280*e*p^5
    +692*e*p^4
    +2128*e*p^3
    +3200*e*p^2
    +1312*e*p
    +128*e
    +110*m^4*p^2
    -102*m^4*p
    +4*m^4
    +222*m^3*p^3
    -212*m^3*p^2
    +832*m^3*p
    +256*m^3
    +90*m^2*p^4
    -270*m^2*p^3
    +164*m^2*p^2
    -856*m^2*p
    -784*m^2
    -200*m*p^5
    -496*m*p^4
    -1072*m*p^3
    -1528*m*p^2
    -656*m*p
    +64*m
    +60*p^6
    +288*p^5
    +372*p^4
    -72*p^3
    -336*p^2
    -96*p

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m t e : ResidueField O}

theorem nextsecond2iD (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (a : second2h p t m e=0) : third2iD p t m e=0 := by
  have num := num2g (h:=h) (η:=η) co
  have r := (((((((negPair74 (((num 12).times (hp.times hp)).times (hp.times (hp.times hp)))).add (((num 40).times (hp.times hp)).times (hp.times (hp.times hm)))).add ((negPair74 (((num 50).times (hp.times hp)).times (hp.times (hp.times he)))).add (negPair74 (((num 42).times hp).times (hp.times (hp.times hp)))))).add (((negPair74 (((num 12).times (hp.times hp)).times (hp.times (ht.times he)))).add (negPair74 (((num 36).times hp).times (hp.times (hp.times ht))))).add ((negPair74 (((num 26).times (hp.times hp)).times (hp.times (hm.times hm)))).add ((((num 92).times (hp.times hp)).times (hp.times (hm.times he))).add (((num 46).times hp).times (hp.times (hp.times hm))))))).add ((((negPair74 (((num 76).times (hp.times hp)).times (hp.times (he.times he)))).add (negPair74 (((num 52).times hp).times (hp.times (hp.times he))))).add ((negPair74 (((num 12).times hp).times (hp.times hp))).add ((((num 20).times hp).times (hp.times (ht.times ht))).add (((num 20).times (hp.times hp)).times (ht.times (hm.times hm)))))).add (((negPair74 (((num 49).times (hp.times hp)).times (ht.times (hm.times he)))).add (negPair74 (((num 38).times hp).times (hp.times (ht.times hm))))).add ((((num 24).times (hp.times hp)).times (ht.times (he.times he))).add ((((num 88).times hp).times (hp.times (ht.times he))).add (negPair74 (((num 156).times hp).times (hp.times ht)))))))).add (((((negPair74 (((num 26).times (hp.times hp)).times (hm.times (hm.times hm)))).add (((num 68).times (hp.times hp)).times (hm.times (hm.times he)))).add ((((num 50).times hp).times (hp.times (hm.times hm))).add (negPair74 (((num 52).times (hp.times hp)).times (hm.times (he.times he)))))).add (((negPair74 (((num 152).times hp).times (hp.times (hm.times he)))).add (((num 144).times hp).times (hp.times hm))).add ((((num 8).times (hp.times hp)).times (he.times (he.times he))).add ((((num 120).times hp).times (hp.times (he.times he))).add (negPair74 (((num 360).times hp).times (hp.times he))))))).add (((((num 72).times (hp.times hp)).add (((num 16).times hp).times (ht.times (ht.times hm)))).add ((negPair74 (((num 14).times hp).times (ht.times (ht.times he)))).add ((((num 52).times hp).times (ht.times ht)).add (((num 16).times (hp.times ht)).times (hm.times (hm.times hm)))))).add (((negPair74 (((num 32).times (hp.times ht)).times (hm.times (hm.times he)))).add (((num 14).times hp).times (ht.times (hm.times hm)))).add ((((num 20).times (hp.times ht)).times (hm.times (he.times he))).add ((((num 10).times hp).times (ht.times (hm.times he))).add (negPair74 (((num 34).times hp).times (ht.times hm))))))))).add ((((((negPair74 (((num 4).times (hp.times ht)).times (he.times (he.times he)))).add (negPair74 (((num 8).times hp).times (ht.times (he.times he))))).add ((((num 104).times hp).times (ht.times he)).add (negPair74 ((num 132).times (hp.times ht))))).add (((((num 42).times hp).times (hm.times (hm.times hm))).add (negPair74 (((num 64).times hp).times (hm.times (hm.times he))))).add ((negPair74 (((num 176).times hp).times (hm.times hm))).add ((negPair74 (((num 16).times hp).times (hm.times (he.times he)))).add (((num 360).times hp).times (hm.times he)))))).add (((((num 176).times (hp.times hm)).add (((num 16).times hp).times (he.times (he.times he)))).add ((negPair74 (((num 192).times hp).times (he.times he))).add ((negPair74 ((num 352).times (hp.times he))).add ((num 48).times hp)))).add (((negPair74 (((num 4).times ht).times (ht.times ht))).add (negPair74 (((num 4).times ht).times (ht.times (hm.times hm))))).add ((((num 1).times ht).times (ht.times (hm.times he))).add ((((num 12).times ht).times (ht.times hm)).add (((num 2).times ht).times (ht.times (he.times he)))))))).add (((((negPair74 (((num 26).times ht).times (ht.times he))).add ((num 42).times (ht.times ht))).add ((negPair74 (((num 20).times ht).times (hm.times (hm.times hm)))).add (((num 18).times ht).times (hm.times (hm.times he))))).add (((((num 86).times ht).times (hm.times hm)).add (negPair74 (((num 4).times ht).times (hm.times (he.times he))))).add ((negPair74 (((num 12).times ht).times (hm.times he))).add ((negPair74 ((num 136).times (ht.times hm))).add (negPair74 (((num 32).times ht).times (he.times he))))))).add (((((num 200).times (ht.times he)).add (negPair74 ((num 24).times ht))).add ((negPair74 (((num 28).times hm).times (hm.times hm))).add ((((num 176).times hm).times (hm.times he)).add (negPair74 ((num 40).times (hm.times hm)))))).add (((negPair74 (((num 112).times hm).times (he.times he))).add (negPair74 ((num 240).times (hm.times he)))).add (((num 80).times hm).add (((num 256).times (he.times he)).add (negPair74 ((num 32).times he)))))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at r
  unfold second2h at a
  have z := r.zero g (by linear_combination a)
  unfold dt2h at z
  unfold third2iD
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower
