import Poly82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem carry82_0 {F : Type} [Field F] {O : ValuationSubring F} {η σ a x y d p c f q e : F}
    {a₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^2 * val82_0 a x y d p c f q e / σ)
      (val82_0 a₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((num 6).mul ha).mul (hx.mul hf)).add
    ((((num 6).mul ha).mul (hy.mul hq)).add
    ((num 6).mul (ha.mul hc)))).add
    ((((num 21).mul (hx.pow 2)).mul (hd.mul he)).neg.add
    ((((num 18).mul hx).mul (hy.mul (hp.mul he))).add
    (((num 6).mul (hy.pow 2)).mul (hd.mul he)))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_0
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82P0 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^2 * poly82P0 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82P0 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82P0
  exact (carry82_0 ha hx hy hd hp hc hf hq he)

theorem carry82_1 {F : Type} [Field F] {O : ValuationSubring F} {η σ a x y d p f q z r e : F}
    {a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^3 * val82_1 a x y d p f q z r e / σ)
      (val82_1 a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((num 6).mul ha).mul (hx.mul hz)).add
    ((((num 6).mul ha).mul (hy.mul hr)).add
    (((num 18).mul ha).mul (hd.mul hf)))).add
    (((((num 18).mul ha).mul (hp.mul hq)).add
    (((num 48).mul hx).mul ((hd.pow 2).mul he)).neg).add
    ((((num 30).mul hx).mul ((hp.pow 2).mul he)).add
    (((num 30).mul hy).mul (hd.mul (hp.mul he))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_1
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82P1 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^3 * poly82P1 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82P1 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82P1
  exact (carry82_1 ha hx hy hd hp hf hq hz hr he)

theorem carry82_2 {F : Type} [Field F] {O : ValuationSubring F} {η σ a x y d p z r M N e : F}
    {a₀ x₀ y₀ d₀ p₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_2 a x y d p z r M N e / σ)
      (val82_2 a₀ x₀ y₀ d₀ p₀ z₀ r₀ M₀ N₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((num 6).mul ha).mul (hx.mul hM)).add
    ((((num 6).mul ha).mul (hy.mul hN)).add
    (((num 24).mul ha).mul (hd.mul hz)))).add
    ((((num 24).mul ha).mul (hp.mul hr)).add
    (((num 48).mul ((hd.pow 3).mul he)).neg.add
    (((num 60).mul hd).mul ((hp.pow 2).mul he)))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_2
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82P2 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * poly82P2 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82P2 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82P2
  exact (carry82_2 ha hx hy hd hp hz hr hM hN he)

theorem carry82_3 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w x y d p f q z r e : F}
    {a₀ b₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^3 * val82_3 a b w x y d p f q z r e / σ)
      (val82_3 a₀ b₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 10).mul ha).mul (hb.mul ((hd.pow 2).mul he))).add
    (((num 10).mul ha).mul (hb.mul ((hp.pow 2).mul he)))).add
    ((((num 6).mul ha).mul (hx.mul hr)).neg.add
    (((num 6).mul ha).mul (hy.mul hz)))).add
    (((((num 6).mul ha).mul (hd.mul hq)).neg.add
    (((num 6).mul ha).mul (hp.mul hf))).add
    ((((num 10).mul (hw.pow 2)).mul ((hd.pow 2).mul he)).add
    ((((num 10).mul (hw.pow 2)).mul ((hp.pow 2).mul he)).add
    (((num 45).mul hx).mul (hd.mul (hp.mul he))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_3
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_4 {F : Type} [Field F] {O : ValuationSubring F} {η σ y d p e : F}
    {y₀ d₀ p₀ e₀ : ResidueField O}
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^3 * val82_4 y d p e / σ)
      (val82_4 y₀ d₀ p₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((num 3).mul hy).mul ((hd.pow 2).mul he)).add
    (((num 12).mul hy).mul ((hp.pow 2).mul he)))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_4
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82H0 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^3 * poly82H0 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82H0 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82H0
  simp only [mul_add,add_div]
  exact ((carry82_3 ha hb hw hx hy hd hp hf hq hz hr he).add
    (carry82_4 hy hd hp he))

theorem carry82_5 {F : Type} [Field F] {O : ValuationSubring F} {η σ a d p z r e : F}
    {a₀ d₀ p₀ z₀ r₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_5 a d p z r e / σ)
      (val82_5 a₀ d₀ p₀ z₀ r₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((num 6).mul ha).mul (hd.mul hz)).add
    (((num 6).mul ha).mul (hp.mul hr))).add
    (((num 24).mul ((hd.pow 3).mul he)).neg.add
    (((num 3).mul hd).mul ((hp.pow 2).mul he))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_5
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82G0 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * poly82G0 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82G0 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82G0
  exact (carry82_5 ha hd hp hz hr he)

theorem carry82_6 {F : Type} [Field F] {O : ValuationSubring F} {η σ a d p M N : F}
    {a₀ d₀ p₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^5 * val82_6 a d p M N / σ)
      (val82_6 a₀ d₀ p₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((num 6).mul ha).mul (hd.mul hM)).add
    (((num 6).mul ha).mul (hp.mul hN)))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_6
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82G1 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^5 * poly82G1 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82G1 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82G1
  exact (carry82_6 ha hd hp hM hN)

theorem carry82_7 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b t x y d p c q z r M N : F}
    {a₀ b₀ t₀ x₀ y₀ d₀ p₀ c₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_7 a b t x y d p c q z r M N / σ)
      (val82_7 a₀ b₀ t₀ x₀ y₀ d₀ p₀ c₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 48).mul ((ha.pow 4).mul (ht.pow 4))).mul (hd.mul (hp.mul hc))).add
    (((num 6).mul (ha.pow 3)).mul (hb.mul ((hx.pow 3).mul hN))).neg).add
    ((((num 6).mul ((ha.pow 3).mul hb)).mul ((hx.pow 2).mul (hy.mul hM))).add
    (((num 48).mul ((ha.pow 3).mul hb)).mul ((hx.pow 2).mul (hd.mul hr))).neg)).add
    (((((num 32).mul ((ha.pow 3).mul hb)).mul ((hx.pow 2).mul (hp.mul hz))).add
    (((num 6).mul ((ha.pow 3).mul hb)).mul (hx.mul ((hy.pow 2).mul hN))).neg).add
    ((((num 16).mul ((ha.pow 3).mul hb)).mul ((hx.mul hy).mul (hd.mul hz))).add
    ((((num 16).mul ((ha.pow 3).mul hb)).mul ((hx.mul hy).mul (hp.mul hr))).neg.add
    (((num 24).mul ((ha.pow 3).mul hb)).mul (hx.mul ((hd.pow 2).mul hq)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_7
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_8 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w t x y d p c f q z r M : F}
    {a₀ b₀ w₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀) :
    Reduces O (η^4 * val82_8 a b w t x y d p c f q z r M / σ)
      (val82_8 a₀ b₀ w₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 96).mul ((ha.pow 3).mul hb)).mul ((hx.mul hd).mul (hp.mul hf))).add
    (((num 120).mul ((ha.pow 3).mul hb)).mul (hx.mul ((hp.pow 2).mul hq)))).add
    ((((num 6).mul (ha.pow 3)).mul (hb.mul ((hy.pow 3).mul hM))).add
    (((num 32).mul ((ha.pow 3).mul hb)).mul ((hy.pow 2).mul (hd.mul hr))).neg)).add
    (((((num 48).mul ((ha.pow 3).mul hb)).mul ((hy.pow 2).mul (hp.mul hz))).add
    (((num 120).mul ((ha.pow 3).mul hb)).mul (hy.mul ((hd.pow 2).mul hf))).neg).add
    ((((num 96).mul ((ha.pow 3).mul hb)).mul ((hy.mul hd).mul (hp.mul hq))).neg.add
    ((((num 24).mul ((ha.pow 3).mul hb)).mul (hy.mul ((hp.pow 2).mul hf))).neg.add
    (((num 474).mul ((ha.pow 3).mul hw)).mul ((ht.pow 2).mul ((hd.pow 2).mul hc)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_8
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_9 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w t x y d p c r M N e : F}
    {a₀ b₀ w₀ t₀ x₀ y₀ d₀ p₀ c₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_9 a b w t x y d p c r M N e / σ)
      (val82_9 a₀ b₀ w₀ t₀ x₀ y₀ d₀ p₀ c₀ r₀ M₀ N₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 54).mul ((ha.pow 3).mul hw)).mul ((ht.pow 2).mul ((hp.pow 2).mul hc))).add
    (((num 464).mul ((ha.pow 2).mul hb)).mul (((hx.pow 2).mul (hd.pow 2)).mul (hp.mul he))).neg).add
    ((((num 120).mul ((ha.pow 2).mul hb)).mul ((hx.pow 2).mul ((hp.pow 3).mul he))).add
    (((num 86).mul ((ha.pow 2).mul hb)).mul ((hx.mul hy).mul ((hd.pow 3).mul he))))).add
    ((((((num 290).mul (ha.pow 2)).mul (hb.mul hx)).mul ((hy.mul hd).mul ((hp.pow 2).mul he))).neg.add
    (((num 208).mul ((ha.pow 2).mul hb)).mul (((hy.pow 2).mul (hd.pow 2)).mul (hp.mul he))).neg).add
    ((((num 12).mul (ha.pow 2)).mul ((hw.pow 2).mul ((hx.pow 3).mul hN))).add
    ((((num 12).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hx.pow 2).mul (hy.mul hM))).neg.add
    (((num 96).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hx.pow 2).mul (hd.mul hr)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_9
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_10 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w x y d p f q z r M N : F}
    {a₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_10 a w x y d p f q z r M N / σ)
      (val82_10 a₀ w₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 4).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hx.pow 2).mul (hp.mul hz))).neg.add
    (((num 12).mul ((ha.pow 2).mul (hw.pow 2))).mul (hx.mul ((hy.pow 2).mul hN)))).add
    ((((num 92).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hx.mul hy).mul (hd.mul hz))).neg.add
    (((num 92).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hx.mul hy).mul (hp.mul hr))))).add
    (((((num 132).mul ((ha.pow 2).mul (hw.pow 2))).mul (hx.mul ((hd.pow 2).mul hq))).add
    (((num 12).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hx.mul hd).mul (hp.mul hf))).neg).add
    ((((num 120).mul ((ha.pow 2).mul (hw.pow 2))).mul (hx.mul ((hp.pow 2).mul hq))).add
    ((((num 12).mul (ha.pow 2)).mul ((hw.pow 2).mul ((hy.pow 3).mul hM))).neg.add
    (((num 4).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hy.pow 2).mul (hd.mul hr)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_10
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_11 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w l x y d p f q z r M N : F}
    {a₀ w₀ l₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_11 a w l x y d p f q z r M N / σ)
      (val82_11 a₀ w₀ l₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 96).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hy.pow 2).mul (hp.mul hz))).neg.add
    (((num 120).mul ((ha.pow 2).mul (hw.pow 2))).mul (hy.mul ((hd.pow 2).mul hf))).neg).add
    ((((num 12).mul ((ha.pow 2).mul (hw.pow 2))).mul ((hy.mul hd).mul (hp.mul hq))).add
    (((num 132).mul ((ha.pow 2).mul (hw.pow 2))).mul (hy.mul ((hp.pow 2).mul hf))).neg)).add
    (((((num 21).mul ((ha.pow 2).mul hw)).mul (hl.mul ((hx.pow 3).mul hM))).neg.add
    (((num 21).mul ((ha.pow 2).mul hw)).mul ((hl.mul (hx.pow 2)).mul (hy.mul hN))).neg).add
    ((((num 210).mul ((ha.pow 2).mul hw)).mul ((hl.mul (hx.pow 2)).mul (hd.mul hz))).neg.add
    ((((num 84).mul ((ha.pow 2).mul hw)).mul ((hl.mul (hx.pow 2)).mul (hp.mul hr))).neg.add
    (((num 21).mul ((ha.pow 2).mul hw)).mul ((hl.mul hx).mul ((hy.pow 2).mul hM))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_11
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_12 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w l x y d p f q z r N : F}
    {a₀ w₀ l₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_12 a w l x y d p f q z r N / σ)
      (val82_12 a₀ w₀ l₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((((num 126).mul (ha.pow 2)).mul (hw.mul hl)).mul ((hx.mul hy).mul (hd.mul hr))).neg.add
    ((((num 126).mul (ha.pow 2)).mul (hw.mul hl)).mul ((hx.mul hy).mul (hp.mul hz))).neg).add
    ((((num 378).mul ((ha.pow 2).mul hw)).mul ((hl.mul hx).mul ((hd.pow 2).mul hf))).neg.add
    ((((num 378).mul (ha.pow 2)).mul (hw.mul hl)).mul ((hx.mul hd).mul (hp.mul hq))).neg)).add
    (((((num 21).mul ((ha.pow 2).mul hw)).mul (hl.mul ((hy.pow 3).mul hN))).neg.add
    (((num 84).mul ((ha.pow 2).mul hw)).mul ((hl.mul (hy.pow 2)).mul (hd.mul hz))).neg).add
    ((((num 210).mul ((ha.pow 2).mul hw)).mul ((hl.mul (hy.pow 2)).mul (hp.mul hr))).neg.add
    (((((num 378).mul (ha.pow 2)).mul (hw.mul hl)).mul ((hy.mul hd).mul (hp.mul hf))).neg.add
    (((num 378).mul ((ha.pow 2).mul hw)).mul ((hl.mul hy).mul ((hp.pow 2).mul hq))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_12
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_13 {F : Type} [Field F] {O : ValuationSubring F} {η σ a u x y d p f q z r M N : F}
    {a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hu : Reduces O (u) u₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_13 a u x y d p f q z r M N / σ)
      (val82_13 a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 3).mul (ha.pow 2)).mul (hu.mul ((hx.pow 3).mul hM))).add
    (((num 3).mul ((ha.pow 2).mul hu)).mul ((hx.pow 2).mul (hy.mul hN)))).add
    ((((num 30).mul ((ha.pow 2).mul hu)).mul ((hx.pow 2).mul (hd.mul hz))).add
    (((num 12).mul ((ha.pow 2).mul hu)).mul ((hx.pow 2).mul (hp.mul hr))))).add
    (((((num 3).mul ((ha.pow 2).mul hu)).mul (hx.mul ((hy.pow 2).mul hM))).add
    (((num 18).mul ((ha.pow 2).mul hu)).mul ((hx.mul hy).mul (hd.mul hr)))).add
    ((((num 18).mul ((ha.pow 2).mul hu)).mul ((hx.mul hy).mul (hp.mul hz))).add
    ((((num 54).mul ((ha.pow 2).mul hu)).mul (hx.mul ((hd.pow 2).mul hf))).add
    (((num 54).mul ((ha.pow 2).mul hu)).mul ((hx.mul hd).mul (hp.mul hq)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_13
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_14 {F : Type} [Field F] {O : ValuationSubring F} {η σ a u x y d p f q z r M N : F}
    {a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hu : Reduces O (u) u₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_14 a u x y d p f q z r M N / σ)
      (val82_14 a₀ u₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 3).mul (ha.pow 2)).mul (hu.mul ((hy.pow 3).mul hN))).add
    (((num 12).mul ((ha.pow 2).mul hu)).mul ((hy.pow 2).mul (hd.mul hz)))).add
    ((((num 30).mul ((ha.pow 2).mul hu)).mul ((hy.pow 2).mul (hp.mul hr))).add
    (((num 54).mul ((ha.pow 2).mul hu)).mul ((hy.mul hd).mul (hp.mul hf))))).add
    (((((num 54).mul ((ha.pow 2).mul hu)).mul (hy.mul ((hp.pow 2).mul hq))).add
    (((num 22).mul (ha.pow 2)).mul ((hx.pow 4).mul hM))).add
    ((((num 64).mul (ha.pow 2)).mul ((hx.pow 3).mul (hy.mul hN))).add
    ((((num 308).mul (ha.pow 2)).mul ((hx.pow 3).mul (hd.mul hz))).add
    (((num 214).mul (ha.pow 2)).mul ((hx.pow 3).mul (hp.mul hr)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_14
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_15 {F : Type} [Field F] {O : ValuationSubring F} {η σ a x y d p f q z r M N : F}
    {a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_15 a x y d p f q z r M N / σ)
      (val82_15 a₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 2).mul (ha.pow 2)).mul ((hx.pow 2).mul ((hy.pow 2).mul hM))).neg.add
    (((num 550).mul ((ha.pow 2).mul (hx.pow 2))).mul (hy.mul (hd.mul hr)))).add
    ((((num 6).mul ((ha.pow 2).mul (hx.pow 2))).mul (hy.mul (hp.mul hz))).add
    (((num 72).mul (ha.pow 2)).mul ((hx.pow 2).mul ((hd.pow 2).mul hf))).neg)).add
    (((((num 666).mul ((ha.pow 2).mul (hx.pow 2))).mul (hd.mul (hp.mul hq))).add
    (((num 174).mul (ha.pow 2)).mul ((hx.pow 2).mul ((hp.pow 2).mul hf))).neg).add
    ((((num 64).mul (ha.pow 2)).mul (hx.mul ((hy.pow 3).mul hN))).add
    ((((num 226).mul ((ha.pow 2).mul hx)).mul ((hy.pow 2).mul (hd.mul hz))).neg.add
    (((num 478).mul ((ha.pow 2).mul hx)).mul ((hy.pow 2).mul (hp.mul hr)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_15
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_16 {F : Type} [Field F] {O : ValuationSubring F} {η σ a x y d p c f q z r M : F}
    {a₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀) :
    Reduces O (η^4 * val82_16 a x y d p c f q z r M / σ)
      (val82_16 a₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 210).mul ((ha.pow 2).mul hx)).mul (hy.mul ((hd.pow 2).mul hq))).add
    (((num 102).mul ((ha.pow 2).mul hx)).mul ((hy.mul hd).mul (hp.mul hf))).neg).add
    ((((num 912).mul ((ha.pow 2).mul hx)).mul (hy.mul ((hp.pow 2).mul hq))).add
    (((num 288).mul (ha.pow 2)).mul (hx.mul ((hd.pow 2).mul hc))).neg)).add
    (((((num 84).mul (ha.pow 2)).mul (hx.mul ((hp.pow 2).mul hc))).add
    (((num 24).mul (ha.pow 2)).mul ((hy.pow 4).mul hM)).neg).add
    ((((num 16).mul (ha.pow 2)).mul ((hy.pow 3).mul (hd.mul hr))).add
    ((((num 258).mul (ha.pow 2)).mul ((hy.pow 3).mul (hp.mul hz))).neg.add
    (((num 258).mul (ha.pow 2)).mul ((hy.pow 2).mul ((hd.pow 2).mul hf))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_16
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_17 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w l x y d p c f q e : F}
    {a₀ w₀ l₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_17 a w l x y d p c f q e / σ)
      (val82_17 a₀ w₀ l₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 18).mul ((ha.pow 2).mul (hy.pow 2))).mul (hd.mul (hp.mul hq))).add
    (((num 516).mul (ha.pow 2)).mul ((hy.pow 2).mul ((hp.pow 2).mul hf))).neg).add
    ((((num 48).mul ((ha.pow 2).mul hy)).mul (hd.mul (hp.mul hc))).neg.add
    (((num 508).mul (ha.mul (hw.pow 2))).mul (((hx.pow 2).mul (hd.pow 2)).mul (hp.mul he))))).add
    (((((num 120).mul (ha.mul (hw.pow 2))).mul ((hx.pow 2).mul ((hp.pow 3).mul he))).add
    (((num 248).mul (ha.mul (hw.pow 2))).mul ((hx.mul hy).mul ((hd.pow 3).mul he)))).add
    (((((num 520).mul ha).mul ((hw.pow 2).mul hx)).mul ((hy.mul hd).mul ((hp.pow 2).mul he))).add
    ((((num 116).mul (ha.mul (hw.pow 2))).mul (((hy.pow 2).mul (hd.pow 2)).mul (hp.mul he))).add
    (((num 1155).mul (ha.mul hw)).mul ((hl.mul (hx.pow 2)).mul ((hd.pow 3).mul he)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_17
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_18 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w l v x y d p z r M N e : F}
    {a₀ w₀ l₀ v₀ x₀ y₀ d₀ p₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_18 a w l v x y d p z r M N e / σ)
      (val82_18 a₀ w₀ l₀ v₀ x₀ y₀ d₀ p₀ z₀ r₀ M₀ N₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := (((((((num 861).mul ha).mul (hw.mul hl)).mul (((hx.pow 2).mul hd).mul ((hp.pow 2).mul he))).neg.add
    ((((num 360).mul ha).mul (hw.mul hl)).mul ((hx.mul hy).mul ((hd.pow 2).mul (hp.mul he))))).add
    (((((num 648).mul ha).mul (hw.mul hl)).mul ((hx.mul hy).mul ((hp.pow 3).mul he))).neg.add
    (((num 165).mul (ha.mul hw)).mul ((hl.mul (hy.pow 2)).mul ((hd.pow 3).mul he))))).add
    ((((((num 843).mul ha).mul (hw.mul hl)).mul (((hy.pow 2).mul hd).mul ((hp.pow 2).mul he))).neg.add
    (((num 6).mul (ha.mul hw)).mul (hv.mul ((hx.pow 3).mul hM))).neg).add
    ((((num 6).mul (ha.mul hw)).mul ((hv.mul (hx.pow 2)).mul (hy.mul hN))).neg.add
    ((((num 60).mul (ha.mul hw)).mul ((hv.mul (hx.pow 2)).mul (hd.mul hz))).neg.add
    (((num 24).mul (ha.mul hw)).mul ((hv.mul (hx.pow 2)).mul (hp.mul hr))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_18
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_19 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w v x y d p f q z r M N : F}
    {a₀ w₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀) :
    Reduces O (η^4 * val82_19 a w v x y d p f q z r M N / σ)
      (val82_19 a₀ w₀ v₀ x₀ y₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 6).mul (ha.mul hw)).mul ((hv.mul hx).mul ((hy.pow 2).mul hM))).neg.add
    ((((num 36).mul ha).mul (hw.mul hv)).mul ((hx.mul hy).mul (hd.mul hr))).neg).add
    (((((num 36).mul ha).mul (hw.mul hv)).mul ((hx.mul hy).mul (hp.mul hz))).neg.add
    (((num 108).mul (ha.mul hw)).mul ((hv.mul hx).mul ((hd.pow 2).mul hf))).neg)).add
    ((((((num 108).mul ha).mul (hw.mul hv)).mul ((hx.mul hd).mul (hp.mul hq))).neg.add
    (((num 6).mul (ha.mul hw)).mul (hv.mul ((hy.pow 3).mul hN))).neg).add
    ((((num 24).mul (ha.mul hw)).mul ((hv.mul (hy.pow 2)).mul (hd.mul hz))).neg.add
    ((((num 60).mul (ha.mul hw)).mul ((hv.mul (hy.pow 2)).mul (hp.mul hr))).neg.add
    ((((num 108).mul ha).mul (hw.mul hv)).mul ((hy.mul hd).mul (hp.mul hf))).neg))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_19
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_20 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w u v x y d p q e : F}
    {a₀ w₀ u₀ v₀ x₀ y₀ d₀ p₀ q₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_20 a w u v x y d p q e / σ)
      (val82_20 a₀ w₀ u₀ v₀ x₀ y₀ d₀ p₀ q₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 108).mul (ha.mul hw)).mul ((hv.mul hy).mul ((hp.pow 2).mul hq))).neg.add
    (((num 189).mul (ha.mul hu)).mul ((hx.pow 2).mul ((hd.pow 3).mul he))).neg).add
    ((((num 99).mul (ha.mul hu)).mul (((hx.pow 2).mul hd).mul ((hp.pow 2).mul he))).add
    ((((num 72).mul ha).mul (hu.mul hx)).mul ((hy.mul (hd.pow 2)).mul (hp.mul he))).neg)).add
    (((((num 72).mul (ha.mul hu)).mul ((hx.mul hy).mul ((hp.pow 3).mul he))).add
    (((num 27).mul (ha.mul hu)).mul ((hy.pow 2).mul ((hd.pow 3).mul he))).neg).add
    ((((num 117).mul (ha.mul hu)).mul (((hy.pow 2).mul hd).mul ((hp.pow 2).mul he))).add
    ((((num 2).mul ha).mul ((hx.pow 3).mul ((hd.pow 3).mul he))).add
    (((num 1977).mul (ha.mul (hx.pow 3))).mul (hd.mul ((hp.pow 2).mul he)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_20
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_21 {F : Type} [Field F] {O : ValuationSubring F} {η σ a w v x y d p e : F}
    {a₀ w₀ v₀ x₀ y₀ d₀ p₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hw : Reduces O (w) w₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_21 a w v x y d p e / σ)
      (val82_21 a₀ w₀ v₀ x₀ y₀ d₀ p₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((((num 2618).mul (ha.mul (hx.pow 2))).mul ((hy.mul (hd.pow 2)).mul (hp.mul he))).add
    (((num 1530).mul (ha.mul (hx.pow 2))).mul (hy.mul ((hp.pow 3).mul he)))).add
    ((((num 572).mul (ha.mul hx)).mul ((hy.pow 2).mul ((hd.pow 3).mul he))).add
    (((num 3552).mul (ha.mul hx)).mul (((hy.pow 2).mul hd).mul ((hp.pow 2).mul he))))).add
    (((((num 467).mul (ha.mul (hy.pow 3))).mul ((hd.pow 2).mul (hp.mul he))).add
    (((num 384).mul ha).mul ((hy.pow 3).mul ((hp.pow 3).mul he)))).add
    ((((num 378).mul (hw.mul hv)).mul ((hx.pow 2).mul ((hd.pow 3).mul he))).add
    ((((num 198).mul (hw.mul hv)).mul (((hx.pow 2).mul hd).mul ((hp.pow 2).mul he))).neg.add
    ((((num 144).mul hw).mul (hv.mul hx)).mul ((hy.mul (hd.pow 2)).mul (hp.mul he)))))))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_21
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

theorem carry82_22 {F : Type} [Field F] {O : ValuationSubring F} {η σ w v x y d p e : F}
    {w₀ v₀ x₀ y₀ d₀ p₀ e₀ : ResidueField O}
    (hw : Reduces O (w) w₀)
    (hv : Reduces O (v) v₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * val82_22 w v x y d p e / σ)
      (val82_22 w₀ v₀ x₀ y₀ d₀ p₀ e₀) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have hh := ((((num 144).mul (hw.mul hv)).mul ((hx.mul hy).mul ((hp.pow 3).mul he))).neg.add
    ((((num 54).mul (hw.mul hv)).mul ((hy.pow 2).mul ((hd.pow 3).mul he))).add
    (((num 234).mul (hw.mul hv)).mul (((hy.pow 2).mul hd).mul ((hp.pow 2).mul he))).neg))
  simp only [Nat.cast_ofNat] at hh
  unfold val82_22
  convert hh using 1
  simp only [div_eq_mul_inv]
  ring

set_option linter.unusedVariables false in
theorem carry82B0 {F : Type} [Field F] {O : ValuationSubring F} {η σ a b w l u v t x y d p c f q z r M N e : F}
    {a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀ : ResidueField O}
    (ha : Reduces O (a) a₀)
    (hb : Reduces O (b) b₀)
    (hw : Reduces O (w) w₀)
    (hl : Reduces O (l) l₀)
    (hu : Reduces O (u) u₀)
    (hv : Reduces O (v) v₀)
    (ht : Reduces O (t) t₀)
    (hx : Reduces O (x) x₀)
    (hy : Reduces O (y) y₀)
    (hd : Reduces O (η*d) d₀)
    (hp : Reduces O (η*p) p₀)
    (hc : Reduces O (η^2*c/σ) c₀)
    (hf : Reduces O (η^2*f/σ) f₀)
    (hq : Reduces O (η^2*q/σ) q₀)
    (hz : Reduces O (η^3*z/σ) z₀)
    (hr : Reduces O (η^3*r/σ) r₀)
    (hM : Reduces O (η^4*M/σ) M₀)
    (hN : Reduces O (η^4*N/σ) N₀)
    (he : Reduces O (η*e/σ) e₀) :
    Reduces O (η^4 * poly82B0 a b w l u v t x y d p c f q z r M N e / σ)
      (poly82B0 a₀ b₀ w₀ l₀ u₀ v₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ e₀) := by
  unfold poly82B0
  simp only [mul_add,add_div]
  exact (((((carry82_7 ha hb ht hx hy hd hp hc hq hz hr hM hN).add
    (carry82_8 ha hb hw ht hx hy hd hp hc hf hq hz hr hM)).add
    ((carry82_9 ha hb hw ht hx hy hd hp hc hr hM hN he).add
    (carry82_10 ha hw hx hy hd hp hf hq hz hr hM hN))).add
    (((carry82_11 ha hw hl hx hy hd hp hf hq hz hr hM hN).add
    (carry82_12 ha hw hl hx hy hd hp hf hq hz hr hN)).add
    ((carry82_13 ha hu hx hy hd hp hf hq hz hr hM hN).add
    (carry82_14 ha hu hx hy hd hp hf hq hz hr hM hN)))).add
    ((((carry82_15 ha hx hy hd hp hf hq hz hr hM hN).add
    (carry82_16 ha hx hy hd hp hc hf hq hz hr hM)).add
    ((carry82_17 ha hw hl hx hy hd hp hc hf hq he).add
    (carry82_18 ha hw hl hv hx hy hd hp hz hr hM hN he))).add
    (((carry82_19 ha hw hv hx hy hd hp hf hq hz hr hM hN).add
    (carry82_20 ha hw hu hv hx hy hd hp hq he)).add
    ((carry82_21 ha hw hv hx hy hd hp he).add
    (carry82_22 hw hv hx hy hd hp he)))))

end QSR.Integration.Ord.AxisField.Lower
