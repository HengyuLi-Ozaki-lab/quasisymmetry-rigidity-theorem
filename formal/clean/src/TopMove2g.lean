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

theorem transferTopG2g (sq : s^2 = -4*a^2) (sq' : S^2 = -4*A^2)
    (hs : Reduces O s S)
    (ha : Reduces O a A)
    (hx : Reduces O (η*x) 1) (hp : Reduces O (η^2*p) P) (hf : Reduces O (η^3*f) C)
    (hj : Reduces O (η^4*j) J)
    (hz : Reduces O (L*z) Z) (hd : Reduces O (L*η*d) D)
    (hg : Reduces O (L*η^2*g) G) (hi : Reduces O (L*η^3*i) I)
    (h0 : Reduces O (η*z) 0) (h1 : Reduces O (η^2*d) 0)
    (h2 : Reduces O (η^3*g) 0) (h3 : Reduces O (η^4*i) 0) :
    Reduces O (L*(η^5*leadingG2g a x p f j (s*x+z) (s*p+d) (s*f+g) (s*j+i)))
      (respTopG2g A S P C J Z D G I) := by
  have hy := (hs.mul hx).add h0
  have hy1 := (hs.mul hp).add h1
  have hy2 := (hs.mul hf).add h2
  have hy3 := (hs.mul hj).add h3
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have b0 := (((((((num 240).mul ha).mul (ha.mul hx)).mul ((hx.mul hx).mul (hz.mul hy1))).add
    ((((num 240).mul ha).mul (ha.mul hx)).mul ((hx.mul hx).mul ((hs.mul hx).mul hd)))).add
    (((((num 96).mul ha).mul (ha.mul hx)).mul ((hx.mul hp).mul (hz.mul hy))).add
    ((((num 96).mul ha).mul (ha.mul hx)).mul ((hx.mul hp).mul ((hs.mul hx).mul hz))))).add
    ((((((num 488).mul (ha.mul ha)).mul ((hx.mul hx).mul (hz.mul hy2))).neg).add
    ((((num 488).mul (ha.mul ha)).mul ((hx.mul hx).mul ((hs.mul hx).mul hg))).neg)).add
    (((((num 344).mul (ha.mul ha)).mul ((hx.mul hx).mul (hd.mul hy1))).neg).add
    ((((num 344).mul (ha.mul ha)).mul ((hx.mul hx).mul ((hs.mul hp).mul hd))).neg))))
  have b1 := ((((((num 688).mul (ha.mul ha)).mul ((hx.mul hp).mul (hz.mul hy1))).add
    (((num 688).mul (ha.mul ha)).mul ((hx.mul hp).mul ((hs.mul hx).mul hd)))).add
    ((((num 192).mul (ha.mul ha)).mul ((hx.mul hf).mul (hz.mul hy))).add
    (((num 192).mul (ha.mul ha)).mul ((hx.mul hf).mul ((hs.mul hx).mul hz))))).add
    (((((num 208).mul (ha.mul ha)).mul (hx.mul (hz.mul hy3))).add
    (((num 208).mul (ha.mul ha)).mul (hx.mul ((hs.mul hx).mul hi)))).add
    ((((num 360).mul (ha.mul ha)).mul (hx.mul (hd.mul hy2))).add
    (((num 360).mul (ha.mul ha)).mul (hx.mul ((hs.mul hp).mul hg))))))
  have b2 := (((((((num 96).mul (ha.mul ha)).mul ((hp.mul hp).mul (hz.mul hy))).neg).add
    ((((num 96).mul (ha.mul ha)).mul ((hp.mul hp).mul ((hs.mul hx).mul hz))).neg)).add
    (((((num 48).mul (ha.mul ha)).mul (hp.mul (hz.mul hy2))).neg).add
    ((((num 48).mul (ha.mul ha)).mul (hp.mul ((hs.mul hx).mul hg))).neg))).add
    ((((((num 120).mul (ha.mul ha)).mul (hp.mul (hd.mul hy1))).neg).add
    ((((num 120).mul (ha.mul ha)).mul (hp.mul ((hs.mul hp).mul hd))).neg)).add
    (((((num 264).mul (ha.mul ha)).mul (hf.mul (hz.mul hy1))).neg).add
    ((((num 264).mul (ha.mul ha)).mul (hf.mul ((hs.mul hx).mul hd))).neg))))
  have b3 := (((((((num 96).mul (ha.mul ha)).mul (hj.mul (hz.mul hy))).neg).add
    ((((num 96).mul (ha.mul ha)).mul (hj.mul ((hs.mul hx).mul hz))).neg)).add
    ((((num 24).mul ha).mul (ha.mul (hd.mul hy3))).add
    (((num 24).mul ha).mul (ha.mul ((hs.mul hp).mul hi))))).add
    (((((num 24).mul ha).mul (ha.mul (hg.mul hy2))).add
    (((num 24).mul ha).mul (ha.mul ((hs.mul hf).mul hg)))).add
    ((((num 48).mul (hx.mul hx)).mul ((hz.mul hy).mul (hy.mul hy))).add
    (((num 48).mul (hx.mul hx)).mul (((hs.mul hx).mul hz).mul (hy.mul hy))))))
  have b4 := ((((((num 48).mul (hx.mul hx)).mul (((hs.mul hx).mul (hs.mul hx)).mul (hz.mul hy))).add
    (((num 48).mul (hx.mul hx)).mul (((hs.mul hx).mul (hs.mul hx)).mul ((hs.mul hx).mul hz)))).add
    (((((num 72).mul (hx.mul hz)).mul (hy.mul (hy.mul hy1))).neg).add
    ((((num 72).mul (hx.mul (hs.mul hx))).mul (hz.mul (hy.mul hy1))).neg))).add
    ((((((num 72).mul (hx.mul (hs.mul hx))).mul ((hs.mul hx).mul (hz.mul hy1))).neg).add
    ((((num 72).mul (hx.mul (hs.mul hx))).mul ((hs.mul hx).mul ((hs.mul hx).mul hd))).neg)).add
    (((((num 12).mul (hp.mul hz)).mul (hy.mul (hy.mul hy))).neg).add
    ((((num 12).mul (hp.mul (hs.mul hx))).mul (hz.mul (hy.mul hy))).neg))))
  have b5 := ((((((num 12).mul (hp.mul (hs.mul hx))).mul ((hs.mul hx).mul (hz.mul hy))).neg).add
    (((((num 12).mul (hp.mul (hs.mul hx))).mul ((hs.mul hx).mul ((hs.mul hx).mul hz))).neg).add
    (((num 96).mul hz).mul (hy.mul (hy1.mul hy1))))).add
    ((((num 96).mul (hs.mul hx)).mul (hz.mul (hy1.mul hy1))).add
    ((((num 96).mul (hs.mul hx)).mul ((hs.mul hx).mul (hd.mul hy1))).add
    (((num 96).mul (hs.mul hx)).mul ((hs.mul hx).mul ((hs.mul hp).mul hd))))))
  have out := ((b0.add (b1.add b2)).add (b3.add (b4.add b5)))
  simp only [Nat.cast_ofNat] at out
  have u := leading_null2g a s x p f j sq
  unfold leadingG2g at u
  unfold leadingG2g respTopG2g
  convert out using 1
  · linear_combination L*η^5*u
  · linear_combination -(192*D*P*S
    -72*D*S
    +192*P^2*S*Z
    -264*P*S*Z
    +192*S*Z)*sq'

end QSR.Integration.Ord.AxisField.Lower
