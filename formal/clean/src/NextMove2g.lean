import FormsG2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 250000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] {O : ValuationSubring F}
variable {a b lam w t r6 r7 r8 x p f j y y1 y2 y3 η L s z d g i : F}
variable {A B R W T R6 R7 R8 P C J S Z D G I : ResidueField O}

theorem transferSecondG2g (sq' : S^2 = -4*A^2)
    (hb : Reduces O b B) (hlam : Reduces O lam R) (hw : Reduces O w W)
    (ht : Reduces O (η*t) T) (hr6 : Reduces O r6 R6)
    (hr7 : Reduces O r7 R7) (hr8 : Reduces O r8 R8)
    (ha : Reduces O a A)
    (hx : Reduces O (η*x) 1) (hp : Reduces O (η^2*p) P) (hf : Reduces O (η^3*f) C)
    (hj : Reduces O (η^4*j) J)
    (hy : Reduces O (η*y) S) (hy1 : Reduces O (η^2*y1) (S*P))
    (hy2 : Reduces O (η^3*y2) (S*C)) (hy3 : Reduces O (η^4*y3) (S*J))
    : Reduces O (η^5*trailingG2g a b lam w t r6 r7 r8 x p f j y y1 y2 y3)
      (8*A^4*T*(115*P+2*C-15*P^2)) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have b0 := ((((((((num 624).mul ha).mul (ha.mul (ha.mul ha))).mul ((hw.mul (hx.mul hx)).mul (hx.mul (hx.mul hx)))).neg).add
    ((((num 400).mul ha).mul (ha.mul (ha.mul ha))).mul ((hw.mul hx).mul (hx.mul (hx.mul hp))))).add
    ((((((num 896).mul ha).mul (ha.mul ha)).mul ((ha.mul hw).mul (hx.mul (hx.mul hf)))).neg).add
    (((((num 544).mul ha).mul (ha.mul ha)).mul ((ha.mul hw).mul (hx.mul (hp.mul hp)))).neg))).add
    ((((((num 304).mul ha).mul (ha.mul ha)).mul ((ha.mul hw).mul (hx.mul hj))).add
    ((((num 768).mul ha).mul (ha.mul ha)).mul ((ha.mul hw).mul (hp.mul hf)))).add
    (((((num 480).mul ha).mul (ha.mul (ha.mul ha))).mul ((ht.mul hr6).mul (hx.mul (hx.mul hp)))).add
    (((((num 240).mul ha).mul (ha.mul ha)).mul ((ha.mul ht).mul (hr6.mul (hx.mul hf)))).neg))))
  have b1 := ((((((((num 240).mul ha).mul (ha.mul ha)).mul ((ha.mul ht).mul (hr6.mul (hp.mul hp)))).neg).add
    ((((num 96).mul ha).mul (ha.mul (ha.mul ha))).mul ((ht.mul hx).mul (hx.mul (hx.mul hx))))).add
    ((((((num 280).mul ha).mul (ha.mul ha)).mul ((ha.mul ht).mul (hx.mul (hx.mul hp)))).neg).add
    ((((num 616).mul ha).mul (ha.mul ha)).mul ((ha.mul ht).mul (hx.mul hf))))).add
    ((((((num 456).mul ha).mul (ha.mul ha)).mul ((ha.mul ht).mul (hp.mul hp))).add
    (((((num 288).mul ha).mul (ha.mul (ha.mul hb))).mul ((ht.mul hr8).mul (hx.mul (hx.mul hp)))).neg)).add
    (((((num 144).mul ha).mul (ha.mul ha)).mul ((hb.mul ht).mul (hr8.mul (hx.mul hf)))).add
    ((((num 144).mul ha).mul (ha.mul ha)).mul ((hb.mul ht).mul (hr8.mul (hp.mul hp)))))))
  have b2 := ((((((((num 192).mul ha).mul (ha.mul (ha.mul hlam))).mul ((hw.mul (hw.mul ht)).mul (hx.mul (hx.mul hp)))).neg).add
    ((((num 96).mul ha).mul (ha.mul (ha.mul hlam))).mul ((hw.mul hw).mul (ht.mul (hx.mul hf))))).add
    (((((num 96).mul ha).mul (ha.mul (ha.mul hlam))).mul ((hw.mul hw).mul (ht.mul (hp.mul hp)))).add
    (((((num 384).mul ha).mul (ha.mul (ha.mul hlam))).mul ((hx.mul hx).mul (hx.mul (hx.mul hy)))).neg))).add
    ((((((num 96).mul ha).mul (ha.mul ha)).mul ((hlam.mul hx).mul (hx.mul (hx.mul hy1)))).add
    ((((num 1344).mul ha).mul (ha.mul ha)).mul ((hlam.mul hx).mul (hx.mul (hp.mul hy))))).add
    (((((num 96).mul ha).mul (ha.mul ha)).mul ((hlam.mul hx).mul (hx.mul hy2))).add
    (((((num 144).mul ha).mul (ha.mul ha)).mul ((hlam.mul hx).mul (hp.mul hy1))).neg))))
  have b3 := ((((((((num 480).mul ha).mul (ha.mul ha)).mul ((hlam.mul hx).mul (hf.mul hy))).neg).add
    ((((num 24).mul (ha.mul ha)).mul ((ha.mul hlam).mul (hx.mul hy3))).neg)).add
    ((((((num 384).mul ha).mul (ha.mul ha)).mul ((hlam.mul hp).mul (hp.mul hy))).neg).add
    ((((num 24).mul (ha.mul ha)).mul ((ha.mul hlam).mul (hp.mul hy2))).neg))).add
    (((((num 24).mul (ha.mul ha)).mul ((ha.mul hlam).mul (hf.mul hy1))).add
    (((num 24).mul (ha.mul ha)).mul ((ha.mul hlam).mul (hj.mul hy)))).add
    ((((((num 528).mul ha).mul (ha.mul (ha.mul hw))).mul ((ht.mul hr7).mul (hx.mul (hx.mul hp)))).neg).add
    ((((num 264).mul ha).mul (ha.mul ha)).mul ((hw.mul ht).mul (hr7.mul (hx.mul hf)))))))
  have b4 := (((((((num 264).mul ha).mul (ha.mul ha)).mul ((hw.mul ht).mul (hr7.mul (hp.mul hp)))).add
    (((((num 36).mul ha).mul (ha.mul hw)).mul ((hx.mul hx).mul (hx.mul (hy.mul hy)))).neg)).add
    (((((num 248).mul ha).mul (ha.mul hw)).mul ((hx.mul hx).mul (hy.mul hy1))).add
    (((((num 616).mul ha).mul (ha.mul hw)).mul ((hx.mul hp).mul (hy.mul hy))).neg))).add
    ((((((num 392).mul (ha.mul ha)).mul ((hw.mul hx).mul (hy.mul hy2))).neg).add
    ((((num 260).mul (ha.mul ha)).mul ((hw.mul hx).mul (hy1.mul hy1))).neg)).add
    ((((num 124).mul (ha.mul ha)).mul ((hw.mul hp).mul (hy.mul hy1))).add
    (((num 168).mul (ha.mul ha)).mul ((hw.mul hf).mul (hy.mul hy))))))
  have b5 := ((((((num 76).mul (ha.mul ha)).mul (hw.mul (hy.mul hy3))).add
    (((num 192).mul (ha.mul ha)).mul (hw.mul (hy1.mul hy2)))).add
    (((((num 120).mul ha).mul (ha.mul ht)).mul ((hr6.mul hx).mul (hy.mul hy1))).add
    ((((num 60).mul (ha.mul ha)).mul ((ht.mul hr6).mul (hy.mul hy2))).neg))).add
    ((((((num 60).mul (ha.mul ha)).mul ((ht.mul hr6).mul (hy1.mul hy1))).neg).add
    ((((num 24).mul ha).mul (ha.mul ht)).mul ((hx.mul hx).mul (hy.mul hy)))).add
    (((((num 228).mul (ha.mul ha)).mul ((ht.mul hx).mul (hy.mul hy1))).neg).add
    ((((num 72).mul (ha.mul ha)).mul ((ht.mul hp).mul (hy.mul hy))).neg))))
  have b6 := ((((((num 150).mul (ha.mul ha)).mul (ht.mul (hy.mul hy2))).add
    (((num 144).mul (ha.mul ha)).mul (ht.mul (hy1.mul hy1)))).add
    ((((((num 72).mul ha).mul (hb.mul ht)).mul ((hr8.mul hx).mul (hy.mul hy1))).neg).add
    (((num 36).mul (ha.mul hb)).mul ((ht.mul hr8).mul (hy.mul hy2))))).add
    (((((num 36).mul (ha.mul hb)).mul ((ht.mul hr8).mul (hy1.mul hy1))).add
    (((((num 48).mul ha).mul (hlam.mul hw)).mul ((hw.mul ht).mul (hx.mul (hy.mul hy1)))).neg)).add
    (((((num 24).mul ha).mul (hlam.mul hw)).mul ((hw.mul ht).mul (hy.mul hy2))).add
    ((((num 24).mul ha).mul (hlam.mul hw)).mul ((hw.mul ht).mul (hy1.mul hy1))))))
  have b7 := ((((((((num 96).mul ha).mul (hlam.mul hx)).mul ((hx.mul hy).mul (hy.mul hy))).neg).add
    (((num 336).mul (ha.mul hlam)).mul ((hx.mul hy).mul (hy.mul hy1)))).add
    ((((num 24).mul (ha.mul hlam)).mul ((hp.mul hy).mul (hy.mul hy))).add
    ((((num 96).mul (ha.mul hlam)).mul (hy.mul (hy.mul hy2))).neg))).add
    ((((((num 132).mul (ha.mul hlam)).mul (hy.mul (hy1.mul hy1))).neg).add
    (((((num 132).mul ha).mul (hw.mul ht)).mul ((hr7.mul hx).mul (hy.mul hy1))).neg)).add
    ((((num 66).mul (ha.mul hw)).mul ((ht.mul hr7).mul (hy.mul hy2))).add
    (((num 66).mul (ha.mul hw)).mul ((ht.mul hr7).mul (hy1.mul hy1))))))
  have b8 := ((((num 30).mul (hw.mul hx)).mul ((hy.mul hy).mul (hy.mul hy))).add
    ((((num 117).mul (hw.mul hy)).mul (hy.mul (hy.mul hy1))).neg))
  have out := (((b0.add b1).add (b2.add b3)).add ((b4.add b5).add (b6.add (b7.add b8))))
  simp only [Nat.cast_ofNat] at out
  unfold trailingG2g
  convert out using 1
  · ring
  · linear_combination -(192*A^2*C*P*W
    -60*A^2*C*R6*T
    +150*A^2*C*T
    -224*A^2*C*W
    +76*A^2*J*W
    -60*A^2*P^2*R6*T
    +144*A^2*P^2*T
    -136*A^2*P^2*W
    +120*A^2*P*R6*T
    -300*A^2*P*T
    +100*A^2*P*W
    +24*A^2*T
    -156*A^2*W
    +36*A*B*C*R8*T
    +36*A*B*P^2*R8*T
    -72*A*B*P*R8*T
    -96*A*C*R*S
    +24*A*C*R*T*W^2
    +66*A*C*R7*T*W
    -132*A*R*P^2*S
    +24*A*R*P^2*T*W^2
    +360*A*R*P*S
    -48*A*R*P*T*W^2
    -96*A*R*S
    +66*A*P^2*R7*T*W
    -132*A*P*R7*T*W
    -117*P*S^2*W
    +30*S^2*W)*sq'

end QSR.Integration.Ord.AxisField.Lower
