import Data2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000

noncomputable def formP2g {F : Type} [Field F] (k2 a w X x p f y b c : F) : F :=
  (8*a^2*(x*f+p^2-2*X*x*p)+2*(y*c+b^2-2*X*y*b)) +
  (2*a^2*k2*p+w*(x*(4*a^2*x^2+y^2)+5*(4*a^2*x*p+y*b)))

noncomputable def formH2g {F : Type} [Field F] (k2 a w x p f j y b c d : F) : F :=
  -(8*a^2)*(((2*x^2*c+2*x*p*b)+(x*d-2*x*f*y))+((p*c-2*p^2*y)-(f*b+j*y))) +
  (2*a^2*k2*((8*x^2*y+2*x*b)+(4*p*y-c))+
      w*(13*(4*a^2*x^2+y^2)*b+a^2*(24*x*(p*y-x*b)+20*(x*c-f*y))))

noncomputable def respP2g {F : Type} [Field F] (a s t p f l z d g : F) : F :=
  2*s*(g+2*p*d+f*z-2*(d+p*z))+2*a^2*t*p*l

noncomputable def respH2g {F : Type} [Field F] (a s t p f j l z d g i : F) : F :=
  -(8*a^2)*(2*g+2*p*d-2*f*z+i-2*p^2*z+p*g-f*d-j*z)+2*a^2*s*t*(8+6*p-f)*l

variable {F : Type} [Field F] {O : ValuationSubring F}
variable {k2 a w X x p f j s η L z d g i : F} {t A W P B J S l Z D G I : ResidueField O}

theorem transferP2g (sq : s^2 = -4*a^2) (sq' : S^2 = -4*A^2)
    (ha : Reduces O a A) (hs : Reduces O s S) (hw : Reduces O w W)
    (hx : Reduces O (η*X) 1) (ht : Reduces O (η*k2) t) (hu : Reduces O (η*x) 1)
    (hp : Reduces O (η^2*p) P) (hf : Reduces O (η^3*f) B)
    (hy : Reduces O (η*z) 0) (hd : Reduces O (η^2*d) 0)
    (hl : Reduces O L l) (hz : Reduces O (L*z) Z)
    (h1 : Reduces O (L*η*d) D) (h2 : Reduces O (L*η^2*g) G) :
    Reduces O (L*(η^3*formP2g k2 a w X x p f (s*x+z) (s*p+d) (s*f+g)))
      (respP2g A S t P B l Z D G) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have b := (hs.mul hu).add hy
  have c := (hs.mul hp).add hd
  have fin := (((num 2).mul hs).mul
    ((((hu.mul h2).add (((num 2).mul hp).mul h1)).add (hf.mul hz)).sub
    (((num 2).mul hx).mul ((hu.mul h1).add (hp.mul hz)))))
  have quad := (num 2).mul (((hy.mul h2).add (hd.mul h1)).sub ((((num 2).mul hx).mul hy).mul h1))
  have fuzz := hl.mul (((((num 2).mul (ha.pow 2)).mul ht).mul hp).add
    (hw.mul ((hu.mul ((((num 4).mul (ha.pow 2)).mul (hu.pow 2)).add (b.pow 2))).add
    ((num 5).mul (((((num 4).mul (ha.pow 2)).mul hu).mul hp).add (b.mul c))))))
  have out := (fin.add quad).add fuzz
  simp only [Nat.cast_ofNat] at out
  unfold formP2g respP2g
  convert out using 1
  · linear_combination 2*L*η^3*(x*f+p^2-2*X*x*p)*sq
  · linear_combination -l*W*(1+5*P)*sq'

theorem transferH2g (sq' : S^2 = -4*A^2)
    (ha : Reduces O a A) (hs : Reduces O s S) (hw : Reduces O w W)
    (ht : Reduces O (η*k2) t) (hu : Reduces O (η*x) 1)
    (hp : Reduces O (η^2*p) P) (hf : Reduces O (η^3*f) B) (hj : Reduces O (η^4*j) J)
    (hy : Reduces O (η*z) 0) (hd : Reduces O (η^2*d) 0) (hg : Reduces O (η^3*g) 0)
    (hl : Reduces O L l) (hz : Reduces O (L*z) Z)
    (h1 : Reduces O (L*η*d) D) (h2 : Reduces O (L*η^2*g) G) (h3 : Reduces O (L*η^3*i) I) :
    Reduces O (L*(η^4*formH2g k2 a w x p f j (s*x+z) (s*p+d) (s*f+g) (s*j+i)))
      (respH2g A S t P B J l Z D G I) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have b := (hs.mul hu).add hy
  have c := (hs.mul hp).add hd
  have e := (hs.mul hf).add hg
  have t1 := (((num 2).mul (hu.pow 2)).mul h2).add ((((num 2).mul hu).mul hp).mul h1)
  have t2 := (hu.mul h3).sub ((((num 2).mul hu).mul hf).mul hz)
  have t3 := (hp.mul h2).sub (((num 2).mul (hp.pow 2)).mul hz)
  have t4 := (hf.mul h1).add (hj.mul hz)
  have top := (((num 8).mul (ha.pow 2)).neg).mul ((t1.add t2).add (t3.sub t4))
  have n1 := (((num 8).mul (hu.pow 2)).mul b).add ((((num 2).mul hu).mul c))
  have n2 := (((num 4).mul hp).mul b).sub e
  have n3 := ((num 13).mul ((((num 4).mul (ha.pow 2)).mul (hu.pow 2)).add (b.pow 2))).mul c
  have n4 := (((num 24).mul hu).mul ((hp.mul b).sub (hu.mul c))).add
    ((num 20).mul ((hu.mul e).sub (hf.mul b)))
  have out := top.add (hl.mul (((((num 2).mul (ha.pow 2)).mul ht).mul (n1.add n2)).add
    (hw.mul (n3.add ((ha.pow 2).mul n4)))))
  simp only [Nat.cast_ofNat] at out
  unfold formH2g respH2g
  convert out using 1
  · ring
  · linear_combination -13*l*W*S*P*sq'

end QSR.Integration.Ord.AxisField.Lower
