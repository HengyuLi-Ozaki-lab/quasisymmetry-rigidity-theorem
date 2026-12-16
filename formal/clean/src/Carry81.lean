import Poly81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem carry81_0 {F : Type} [Field F] {O : ValuationSubring F} {η a b x y d p f q z r M N : F}
    {a₀ b₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_0 a b x y d p f q z r M N)
      (val81_0 a₀ b₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 6).mul (ha.pow 2)).mul (hb.mul ((hx.pow 3).mul hN))).neg.add
    (((num 6).mul ((ha.pow 2).mul hb)).mul ((hx.pow 2).mul (hy.mul hM)))).add
    ((((num 48).mul ((ha.pow 2).mul hb)).mul ((hx.pow 2).mul (hd.mul hr))).neg.add
    ((((num 32).mul ((ha.pow 2).mul hb)).mul ((hx.pow 2).mul (hp.mul hz))).add
    (((num 60).mul ((ha.pow 2).mul hb)).mul ((hx.pow 2).mul (hf.mul hq)))))).add
    (((((num 6).mul ((ha.pow 2).mul hb)).mul (hx.mul ((hy.pow 2).mul hN))).neg.add
    (((num 16).mul ((ha.pow 2).mul hb)).mul ((hx.mul hy).mul (hd.mul hz)))).add
    ((((num 16).mul ((ha.pow 2).mul hb)).mul ((hx.mul hy).mul (hp.mul hr))).neg.add
    ((((num 60).mul ((ha.pow 2).mul hb)).mul (hx.mul (hy.mul (hf.pow 2)))).neg.add
    (((num 60).mul ((ha.pow 2).mul hb)).mul (hx.mul (hy.mul (hq.pow 2))))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_0
  convert hh using 1
  ring

theorem carry81_1 {F : Type} [Field F] {O : ValuationSubring F} {η a b x y d p f q z r M : F}
    {a₀ b₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀) :
    Reduces O (η^4 * val81_1 a b x y d p f q z r M)
      (val81_1 a₀ b₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 24).mul ((ha.pow 2).mul hb)).mul (hx.mul ((hd.pow 2).mul hq))).add
    (((num 96).mul ((ha.pow 2).mul hb)).mul ((hx.mul hd).mul (hp.mul hf)))).add
    ((((num 120).mul ((ha.pow 2).mul hb)).mul (hx.mul ((hp.pow 2).mul hq))).add
    ((((num 6).mul (ha.pow 2)).mul (hb.mul ((hy.pow 3).mul hM))).add
    (((num 32).mul ((ha.pow 2).mul hb)).mul ((hy.pow 2).mul (hd.mul hr))).neg))).add
    (((((num 48).mul ((ha.pow 2).mul hb)).mul ((hy.pow 2).mul (hp.mul hz))).add
    (((num 60).mul ((ha.pow 2).mul hb)).mul ((hy.pow 2).mul (hf.mul hq))).neg).add
    ((((num 120).mul ((ha.pow 2).mul hb)).mul (hy.mul ((hd.pow 2).mul hf))).neg.add
    ((((num 96).mul ((ha.pow 2).mul hb)).mul ((hy.mul hd).mul (hp.mul hq))).neg.add
    (((num 24).mul ((ha.pow 2).mul hb)).mul (hy.mul ((hp.pow 2).mul hf))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_1
  convert hh using 1
  ring

theorem carry81_2 {F : Type} [Field F] {O : ValuationSubring F} {η a w x y d p f q z r M N : F}
    {a₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_2 a w x y d p f q z r M N)
      (val81_2 a₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 12).mul ha).mul ((hw.pow 2).mul ((hx.pow 3).mul hN))).add
    (((num 12).mul (ha.mul (hw.pow 2))).mul ((hx.pow 2).mul (hy.mul hM))).neg).add
    ((((num 96).mul (ha.mul (hw.pow 2))).mul ((hx.pow 2).mul (hd.mul hr))).add
    ((((num 4).mul (ha.mul (hw.pow 2))).mul ((hx.pow 2).mul (hp.mul hz))).neg.add
    (((num 60).mul (ha.mul (hw.pow 2))).mul ((hx.pow 2).mul (hf.mul hq)))))).add
    (((((num 12).mul (ha.mul (hw.pow 2))).mul (hx.mul ((hy.pow 2).mul hN))).add
    (((num 92).mul (ha.mul (hw.pow 2))).mul ((hx.mul hy).mul (hd.mul hz))).neg).add
    ((((num 92).mul (ha.mul (hw.pow 2))).mul ((hx.mul hy).mul (hp.mul hr))).add
    ((((num 60).mul (ha.mul (hw.pow 2))).mul (hx.mul (hy.mul (hf.pow 2)))).neg.add
    (((num 60).mul (ha.mul (hw.pow 2))).mul (hx.mul (hy.mul (hq.pow 2))))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_2
  convert hh using 1
  ring

theorem carry81_3 {F : Type} [Field F] {O : ValuationSubring F} {η a w x y d p f q z r M : F}
    {a₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀) :
    Reduces O (η^4 * val81_3 a w x y d p f q z r M)
      (val81_3 a₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 132).mul (ha.mul (hw.pow 2))).mul (hx.mul ((hd.pow 2).mul hq))).add
    (((num 12).mul (ha.mul (hw.pow 2))).mul ((hx.mul hd).mul (hp.mul hf))).neg).add
    ((((num 120).mul (ha.mul (hw.pow 2))).mul (hx.mul ((hp.pow 2).mul hq))).add
    ((((num 12).mul ha).mul ((hw.pow 2).mul ((hy.pow 3).mul hM))).neg.add
    (((num 4).mul (ha.mul (hw.pow 2))).mul ((hy.pow 2).mul (hd.mul hr)))))).add
    (((((num 96).mul (ha.mul (hw.pow 2))).mul ((hy.pow 2).mul (hp.mul hz))).neg.add
    (((num 60).mul (ha.mul (hw.pow 2))).mul ((hy.pow 2).mul (hf.mul hq))).neg).add
    ((((num 120).mul (ha.mul (hw.pow 2))).mul (hy.mul ((hd.pow 2).mul hf))).neg.add
    ((((num 12).mul (ha.mul (hw.pow 2))).mul ((hy.mul hd).mul (hp.mul hq))).add
    (((num 132).mul (ha.mul (hw.pow 2))).mul (hy.mul ((hp.pow 2).mul hf))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_3
  convert hh using 1
  ring

theorem carry81_4 {F : Type} [Field F] {O : ValuationSubring F} {η a w l x y d p f q z r M N : F}
    {a₀ w₀ l₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_4 a w l x y d p f q z r M N)
      (val81_4 a₀ w₀ l₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 21).mul (ha.mul hw)).mul (hl.mul ((hx.pow 3).mul hM))).neg.add
    (((num 21).mul (ha.mul hw)).mul ((hl.mul (hx.pow 2)).mul (hy.mul hN))).neg).add
    ((((num 210).mul (ha.mul hw)).mul ((hl.mul (hx.pow 2)).mul (hd.mul hz))).neg.add
    ((((num 84).mul (ha.mul hw)).mul ((hl.mul (hx.pow 2)).mul (hp.mul hr))).neg.add
    (((num 63).mul (ha.mul hw)).mul (hl.mul ((hx.pow 2).mul (hf.pow 2)))).neg))).add
    (((((num 63).mul (ha.mul hw)).mul (hl.mul ((hx.pow 2).mul (hq.pow 2)))).neg.add
    (((num 21).mul (ha.mul hw)).mul ((hl.mul hx).mul ((hy.pow 2).mul hM))).neg).add
    (((((num 126).mul ha).mul (hw.mul hl)).mul ((hx.mul hy).mul (hd.mul hr))).neg.add
    (((((num 126).mul ha).mul (hw.mul hl)).mul ((hx.mul hy).mul (hp.mul hz))).neg.add
    (((num 378).mul (ha.mul hw)).mul ((hl.mul hx).mul ((hd.pow 2).mul hf))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_4
  convert hh using 1
  ring

theorem carry81_5 {F : Type} [Field F] {O : ValuationSubring F} {η a w l u x y d p f q z r M N : F}
    {a₀ w₀ l₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_5 a w l u x y d p f q z r M N)
      (val81_5 a₀ w₀ l₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((((num 378).mul ha).mul (hw.mul hl)).mul ((hx.mul hd).mul (hp.mul hq))).neg.add
    (((num 21).mul (ha.mul hw)).mul (hl.mul ((hy.pow 3).mul hN))).neg).add
    ((((num 84).mul (ha.mul hw)).mul ((hl.mul (hy.pow 2)).mul (hd.mul hz))).neg.add
    ((((num 210).mul (ha.mul hw)).mul ((hl.mul (hy.pow 2)).mul (hp.mul hr))).neg.add
    (((num 63).mul (ha.mul hw)).mul (hl.mul ((hy.pow 2).mul (hf.pow 2)))).neg))).add
    (((((num 63).mul (ha.mul hw)).mul (hl.mul ((hy.pow 2).mul (hq.pow 2)))).neg.add
    ((((num 378).mul ha).mul (hw.mul hl)).mul ((hy.mul hd).mul (hp.mul hf))).neg).add
    ((((num 378).mul (ha.mul hw)).mul ((hl.mul hy).mul ((hp.pow 2).mul hq))).neg.add
    ((((num 3).mul ha).mul (hu.mul ((hx.pow 3).mul hM))).add
    (((num 3).mul (ha.mul hu)).mul ((hx.pow 2).mul (hy.mul hN)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_5
  convert hh using 1
  ring

theorem carry81_6 {F : Type} [Field F] {O : ValuationSubring F} {η a u x y d p f q z r M N : F}
    {a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hu : Reduces O (u) u₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_6 a u x y d p f q z r M N)
      (val81_6 a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 30).mul (ha.mul hu)).mul ((hx.pow 2).mul (hd.mul hz))).add
    (((num 12).mul (ha.mul hu)).mul ((hx.pow 2).mul (hp.mul hr)))).add
    ((((num 9).mul ha).mul (hu.mul ((hx.pow 2).mul (hf.pow 2)))).add
    ((((num 9).mul ha).mul (hu.mul ((hx.pow 2).mul (hq.pow 2)))).add
    (((num 3).mul (ha.mul hu)).mul (hx.mul ((hy.pow 2).mul hM)))))).add
    (((((num 18).mul (ha.mul hu)).mul ((hx.mul hy).mul (hd.mul hr))).add
    (((num 18).mul (ha.mul hu)).mul ((hx.mul hy).mul (hp.mul hz)))).add
    ((((num 54).mul (ha.mul hu)).mul (hx.mul ((hd.pow 2).mul hf))).add
    ((((num 54).mul (ha.mul hu)).mul ((hx.mul hd).mul (hp.mul hq))).add
    (((num 3).mul ha).mul (hu.mul ((hy.pow 3).mul hN)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_6
  convert hh using 1
  ring

theorem carry81_7 {F : Type} [Field F] {O : ValuationSubring F} {η a u x y d p f q z r M N : F}
    {a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hu : Reduces O (u) u₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_7 a u x y d p f q z r M N)
      (val81_7 a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 12).mul (ha.mul hu)).mul ((hy.pow 2).mul (hd.mul hz))).add
    (((num 30).mul (ha.mul hu)).mul ((hy.pow 2).mul (hp.mul hr)))).add
    ((((num 9).mul ha).mul (hu.mul ((hy.pow 2).mul (hf.pow 2)))).add
    ((((num 9).mul ha).mul (hu.mul ((hy.pow 2).mul (hq.pow 2)))).add
    (((num 54).mul (ha.mul hu)).mul ((hy.mul hd).mul (hp.mul hf)))))).add
    (((((num 54).mul (ha.mul hu)).mul (hy.mul ((hp.pow 2).mul hq))).add
    (((num 22).mul ha).mul ((hx.pow 4).mul hM))).add
    ((((num 64).mul ha).mul ((hx.pow 3).mul (hy.mul hN))).add
    ((((num 308).mul ha).mul ((hx.pow 3).mul (hd.mul hz))).add
    (((num 214).mul ha).mul ((hx.pow 3).mul (hp.mul hr)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_7
  convert hh using 1
  ring

theorem carry81_8 {F : Type} [Field F] {O : ValuationSubring F} {η a x y d p f q z r M N : F}
    {a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_8 a x y d p f q z r M N)
      (val81_8 a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 60).mul ha).mul ((hx.pow 3).mul (hf.pow 2))).neg.add
    (((num 72).mul ha).mul ((hx.pow 3).mul (hq.pow 2)))).add
    ((((num 2).mul ha).mul ((hx.pow 2).mul ((hy.pow 2).mul hM))).neg.add
    ((((num 550).mul (ha.mul (hx.pow 2))).mul (hy.mul (hd.mul hr))).add
    (((num 6).mul (ha.mul (hx.pow 2))).mul (hy.mul (hp.mul hz)))))).add
    (((((num 120).mul (ha.mul (hx.pow 2))).mul (hy.mul (hf.mul hq))).add
    (((num 72).mul ha).mul ((hx.pow 2).mul ((hd.pow 2).mul hf))).neg).add
    ((((num 666).mul (ha.mul (hx.pow 2))).mul (hd.mul (hp.mul hq))).add
    ((((num 174).mul ha).mul ((hx.pow 2).mul ((hp.pow 2).mul hf))).neg.add
    (((num 64).mul ha).mul (hx.mul ((hy.pow 3).mul hN)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_8
  convert hh using 1
  ring

theorem carry81_9 {F : Type} [Field F] {O : ValuationSubring F} {η a x y d p f q z r : F}
    {a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀) :
    Reduces O (η^4 * val81_9 a x y d p f q z r)
      (val81_9 a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 226).mul (ha.mul hx)).mul ((hy.pow 2).mul (hd.mul hz))).neg.add
    (((num 478).mul (ha.mul hx)).mul ((hy.pow 2).mul (hp.mul hr)))).add
    ((((num 96).mul ha).mul (hx.mul ((hy.pow 2).mul (hf.pow 2)))).neg.add
    ((((num 270).mul ha).mul (hx.mul ((hy.pow 2).mul (hq.pow 2)))).add
    (((num 210).mul (ha.mul hx)).mul (hy.mul ((hd.pow 2).mul hq)))))).add
    (((((num 102).mul (ha.mul hx)).mul ((hy.mul hd).mul (hp.mul hf))).neg.add
    (((num 912).mul (ha.mul hx)).mul (hy.mul ((hp.pow 2).mul hq)))).add
    ((((num 288).mul ha).mul (hx.mul (hd.pow 4))).neg.add
    ((((num 204).mul ha).mul (hx.mul ((hd.pow 2).mul (hp.pow 2)))).neg.add
    (((num 84).mul ha).mul (hx.mul (hp.pow 4)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_9
  convert hh using 1
  ring

theorem carry81_10 {F : Type} [Field F] {O : ValuationSubring F} {η a w v x y d p f q z r M : F}
    {a₀ w₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀) :
    Reduces O (η^4 * val81_10 a w v x y d p f q z r M)
      (val81_10 a₀ w₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 24).mul ha).mul ((hy.pow 4).mul hM)).neg.add
    (((num 16).mul ha).mul ((hy.pow 3).mul (hd.mul hr)))).add
    ((((num 258).mul ha).mul ((hy.pow 3).mul (hp.mul hz))).neg.add
    ((((num 114).mul ha).mul ((hy.pow 3).mul (hf.mul hq))).neg.add
    (((num 258).mul ha).mul ((hy.pow 2).mul ((hd.pow 2).mul hf))).neg))).add
    (((((num 18).mul (ha.mul (hy.pow 2))).mul (hd.mul (hp.mul hq))).add
    (((num 516).mul ha).mul ((hy.pow 2).mul ((hp.pow 2).mul hf))).neg).add
    ((((num 48).mul ha).mul (hy.mul ((hd.pow 3).mul hp))).neg.add
    ((((num 48).mul ha).mul (hy.mul (hd.mul (hp.pow 3)))).neg.add
    (((num 6).mul hw).mul (hv.mul ((hx.pow 3).mul hM))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_10
  convert hh using 1
  ring

theorem carry81_11 {F : Type} [Field F] {O : ValuationSubring F} {η w v x y d p f q z r M N : F}
    {w₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (hw : Reduces O (w) w₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_11 w v x y d p f q z r M N)
      (val81_11 w₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 6).mul (hw.mul hv)).mul ((hx.pow 2).mul (hy.mul hN))).neg.add
    (((num 60).mul (hw.mul hv)).mul ((hx.pow 2).mul (hd.mul hz))).neg).add
    ((((num 24).mul (hw.mul hv)).mul ((hx.pow 2).mul (hp.mul hr))).neg.add
    ((((num 18).mul hw).mul (hv.mul ((hx.pow 2).mul (hf.pow 2)))).neg.add
    (((num 18).mul hw).mul (hv.mul ((hx.pow 2).mul (hq.pow 2)))).neg))).add
    (((((num 6).mul (hw.mul hv)).mul (hx.mul ((hy.pow 2).mul hM))).neg.add
    (((num 36).mul (hw.mul hv)).mul ((hx.mul hy).mul (hd.mul hr))).neg).add
    ((((num 36).mul (hw.mul hv)).mul ((hx.mul hy).mul (hp.mul hz))).neg.add
    ((((num 108).mul (hw.mul hv)).mul (hx.mul ((hd.pow 2).mul hf))).neg.add
    (((num 108).mul (hw.mul hv)).mul ((hx.mul hd).mul (hp.mul hq))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_11
  convert hh using 1
  ring

theorem carry81_12 {F : Type} [Field F] {O : ValuationSubring F} {η w v y d p f q z r N : F}
    {w₀ v₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ N₀ : ResidueField O}
    (hw : Reduces O (w) w₀)
    (hv : Reduces O (v) v₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * val81_12 w v y d p f q z r N)
      (val81_12 w₀ v₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((num 6).mul hw).mul (hv.mul ((hy.pow 3).mul hN))).neg.add
    ((((num 24).mul (hw.mul hv)).mul ((hy.pow 2).mul (hd.mul hz))).neg.add
    (((num 60).mul (hw.mul hv)).mul ((hy.pow 2).mul (hp.mul hr))).neg)).add
    (((((num 18).mul hw).mul (hv.mul ((hy.pow 2).mul (hf.pow 2)))).neg.add
    (((num 18).mul hw).mul (hv.mul ((hy.pow 2).mul (hq.pow 2)))).neg).add
    ((((num 108).mul (hw.mul hv)).mul ((hy.mul hd).mul (hp.mul hf))).neg.add
    (((num 108).mul (hw.mul hv)).mul (hy.mul ((hp.pow 2).mul hq))).neg)))
  simp only [Nat.cast_ofNat] at hh
  unfold val81_12
  convert hh using 1
  ring

theorem carry81 {F : Type} [Field F] {O : ValuationSubring F} {η a b w l u v x y d p f q z r M N : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f) f₀)
    (hq : Reduces O (η^2*q) q₀)
    (hz : Reduces O (η^3*z) z₀)
    (hr : Reduces O (η^3*r) r₀)
    (hM : Reduces O (η^4*M) M₀)
    (hN : Reduces O (η^4*N) N₀) :
    Reduces O (η^4 * poly81 a b w l u v x y d p f q z r M N)
      (poly81 a₀ b₀ w₀ l₀ u₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  unfold poly81
  simp only [mul_add]
  exact ((((carry81_0 ha hb hx hy hd hp hf hq hz hr hM hN).add
    ((carry81_1 ha hb hx hy hd hp hf hq hz hr hM).add
    (carry81_2 ha hw hx hy hd hp hf hq hz hr hM hN))).add
    ((carry81_3 ha hw hx hy hd hp hf hq hz hr hM).add
    ((carry81_4 ha hw hl hx hy hd hp hf hq hz hr hM hN).add
    (carry81_5 ha hw hl hu hx hy hd hp hf hq hz hr hM hN)))).add
    (((carry81_6 ha hu hx hy hd hp hf hq hz hr hM hN).add
    ((carry81_7 ha hu hx hy hd hp hf hq hz hr hM hN).add
    (carry81_8 ha hx hy hd hp hf hq hz hr hM hN))).add
    (((carry81_9 ha hx hy hd hp hf hq hz hr).add
    (carry81_10 ha hw hv hx hy hd hp hf hq hz hr hM)).add
    ((carry81_11 hw hv hx hy hd hp hf hq hz hr hM hN).add
    (carry81_12 hw hv hy hd hp hf hq hz hr hN)))))

end QSR.Integration.Ord.AxisField.Lower
