import Poly86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

theorem carry86P0 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d c f e : F} { a₀ x₀ d₀ c₀ f₀ e₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hc : Reduces J (τ^2*β^2*c/σ) c₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    : Reduces J (β^2 * τ^2 * raw86P0 a x d c f e / σ)
      (eval86P0 a₀ x₀ d₀ c₀ f₀ e₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((num 2).mul ha).mul (hf.mul hx)).add
    (((num 2).mul (ha.mul hc)).add
    ((((num 7).neg).mul hd).mul (he.mul (hx.pow 2)))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86P0 eval86P0
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^2*σ⁻¹*(((-7)*d)*(e*(x^2)))) * (mul_inv_cancel₀ _nb)

theorem carry86P1 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p f q z e : F} { a₀ x₀ d₀ p₀ f₀ q₀ z₀ e₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    : Reduces J (β^2 * τ^3 * raw86P1 a x d p f q z e / σ)
      (eval86P1 a₀ x₀ d₀ p₀ f₀ q₀ z₀ e₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 2).mul ha).mul (hx.mul hz)).add
    (((num 6).mul ha).mul (hd.mul hf))).add
    ((((num 6).mul ha).mul (hp.mul hq)).add
    (((((num 16).neg).mul he).mul (hx.mul (hd.pow 2))).add
    (((num 10).mul he).mul (hx.mul (hp.pow 2))))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86P1 eval86P1
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^3*σ⁻¹*((((-16)*e)*(x*(d^2)))+((10*e)*(x*(p^2))))) * (mul_inv_cancel₀ _nb)

theorem carry86P2 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p f q z r M e : F} { a₀ x₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ e₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hM : Reduces J (τ^4*β*M/σ) M₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^2 * τ^4 * raw86P2 a x d p f q z r M e / σ)
      (eval86P2 a₀ x₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ e₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 2).mul hM).mul (ha.mul hx)).add
    ((((num 8).mul ha).mul (hd.mul hz)).add
    (((num 8).mul ha).mul (hp.mul hr)))).add
    (((((num 6).mul (ha.mul (hf.pow 2))).mul (hσ.pow 1)).add
    (((num 6).mul (ha.mul (hq.pow 2))).mul (hσ.pow 1))).add
    ((((num 16).neg).mul (he.mul (hd.pow 3))).add
    (((num 20).mul hd).mul (he.mul (hp.pow 2))))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86P2 eval86P2
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^4*σ⁻¹*(((-16)*(e*(d^3)))+((20*d)*(e*(p^2))))) * (mul_inv_cancel₀ _nb) - (β^2*τ^4*σ⁻¹*((6*(a*(f^2)))+(6*(a*(q^2))))) * (mul_inv_cancel₀ _ns)

theorem carry86P3 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p f q z r M N L : F} { a₀ x₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ L₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hM : Reduces J (τ^4*β*M/σ) M₀)
    (hN : Reduces J (τ^4*β*N/σ) N₀)
    (hL : Reduces J (τ^5*β*L/σ) L₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^2 * τ^5 * raw86P3 a x d p f q z r M N L / σ)
      (eval86P3 a₀ x₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ L₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 2).mul hL).mul (ha.mul hx)).add
    (((num 10).mul hM).mul (ha.mul hd))).add
    ((((num 10).mul hN).mul (ha.mul hp)).add
    (((((num 20).mul ha).mul (hf.mul hz)).mul (hσ.pow 1)).add
    ((((num 20).mul ha).mul (hq.mul hr)).mul (hσ.pow 1)))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86P3 eval86P3
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^5*σ⁻¹*(((20*a)*(f*z))+((20*a)*(q*r)))) * (mul_inv_cancel₀ _ns)

theorem carry86H0 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p f q r e : F} { a₀ x₀ d₀ p₀ f₀ q₀ r₀ e₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    : Reduces J (β^2 * τ^3 * raw86H0 a x d p f q r e / σ)
      (eval86H0 a₀ x₀ d₀ p₀ f₀ q₀ r₀ e₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 2).neg).mul ha).mul (hr.mul hx)).add
    ((((num 2).neg).mul ha).mul (hd.mul hq))).add
    ((((num 2).mul ha).mul (hf.mul hp)).add
    ((((num 15).neg).mul hd).mul (he.mul (hp.mul hx)))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86H0 eval86H0
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^3*σ⁻¹*(((-15)*d)*(e*(p*x)))) * (mul_inv_cancel₀ _nb)

theorem carry86H1 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p z r N e : F} { a₀ x₀ d₀ p₀ z₀ r₀ N₀ e₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hN : Reduces J (τ^4*β*N/σ) N₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    : Reduces J (β^2 * τ^4 * raw86H1 a x d p z r N e / σ)
      (eval86H1 a₀ x₀ d₀ p₀ z₀ r₀ N₀ e₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 2).neg).mul hN).mul (ha.mul hx)).add
    ((((num 4).neg).mul ha).mul (hd.mul hr))).add
    ((((num 4).mul ha).mul (hp.mul hz)).add
    (((((num 14).neg).mul he).mul (hp.mul (hd.pow 2))).add
    ((num 4).mul (he.mul (hp.pow 3))))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86H1 eval86H1
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^4*σ⁻¹*((4*(e*(p^3)))+(((-14)*e)*(p*(d^2))))) * (mul_inv_cancel₀ _nb)

theorem carry86H2 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p f q z r M N T : F} { a₀ x₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ T₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hM : Reduces J (τ^4*β*M/σ) M₀)
    (hN : Reduces J (τ^4*β*N/σ) N₀)
    (hT : Reduces J (τ^5*β*T/σ) T₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^2 * τ^5 * raw86H2 a x d p f q z r M N T / σ)
      (eval86H2 a₀ x₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ T₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((num 2).neg).mul hT).mul (ha.mul hx)).add
    ((((num 6).neg).mul hN).mul (ha.mul hd))).add
    ((((num 6).mul hM).mul (ha.mul hp)).add
    ((((((num 4).neg).mul ha).mul (hf.mul hr)).mul (hσ.pow 1)).add
    ((((num 4).mul ha).mul (hq.mul hz)).mul (hσ.pow 1)))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86H2 eval86H2
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^5*σ⁻¹*((((-4)*a)*(f*r))+((4*a)*(q*z)))) * (mul_inv_cancel₀ _ns)

theorem carry86G0 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a d p f q z r e : F} { a₀ d₀ p₀ f₀ q₀ z₀ r₀ e₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^2 * τ^4 * raw86G0 a d p f q z r e / σ)
      (eval86G0 a₀ d₀ p₀ f₀ q₀ z₀ r₀ e₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 2).mul ha).mul (hd.mul hz)).add
    ((((num 2).mul ha).mul (hp.mul hr)).add
    (((num 2).mul (ha.mul (hf.pow 2))).mul (hσ.pow 1)))).add
    ((((num 2).mul (ha.mul (hq.pow 2))).mul (hσ.pow 1)).add
    ((((num 8).neg).mul (he.mul (hd.pow 3))).add
    (hd.mul (he.mul (hp.pow 2))))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86G0 eval86G0
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^4*σ⁻¹*(((-8)*(e*(d^3)))+(d*(e*(p^2))))) * (mul_inv_cancel₀ _nb) - (β^2*τ^4*σ⁻¹*((2*(a*(f^2)))+(2*(a*(q^2))))) * (mul_inv_cancel₀ _ns)

theorem carry86G1 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a d p f q z r M N : F} { a₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hM : Reduces J (τ^4*β*M/σ) M₀)
    (hN : Reduces J (τ^4*β*N/σ) N₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^2 * τ^5 * raw86G1 a d p f q z r M N / σ)
      (eval86G1 a₀ d₀ p₀ f₀ q₀ z₀ r₀ M₀ N₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((num 2).mul hM).mul (ha.mul hd)).add
    (((num 2).mul hN).mul (ha.mul hp))).add
    (((((num 6).mul ha).mul (hf.mul hz)).mul (hσ.pow 1)).add
    ((((num 6).mul ha).mul (hq.mul hr)).mul (hσ.pow 1))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86G1 eval86G1
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^2*τ^5*σ⁻¹*(((6*a)*(f*z))+((6*a)*(q*r)))) * (mul_inv_cancel₀ _ns)

theorem carry86B0 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a b w t x y d p c f q z r M e : F} { a₀ b₀ w₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ e₀ β₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hb : Reduces J (b) b₀)
    (hw : Reduces J (w) w₀)
    (ht : Reduces J (t) t₀)
    (hx : Reduces J (β*x) x₀)
    (hy : Reduces J (β*y) y₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hc : Reduces J (τ^2*β^2*c/σ) c₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hM : Reduces J (τ^4*β*M/σ) M₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    (hβ : Reduces J (β) β₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^5 * τ^4 * raw86B0 a b w t x y d p c f q z r M e / σ)
      (eval86B0 a₀ b₀ w₀ t₀ x₀ y₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ e₀ β₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := ((((((((num 48).mul (hc.mul hd)).mul (hp.mul ((ha.pow 3).mul (ht.pow 4)))).mul (hβ.pow 1)).add
    (((((num 48).neg).mul (hb.mul hc)).mul (hd.mul (hp.mul (ha.pow 2)))).mul (hβ.pow 1))).add
    (((((num 474).mul (hc.mul hw)).mul ((ha.pow 2).mul ((hd.pow 2).mul (ht.pow 2)))).mul (hβ.pow 1)).add
    ((((num 54).mul (hc.mul hw)).mul ((ha.pow 2).mul ((hp.pow 2).mul (ht.pow 2)))).mul (hβ.pow 1)))).add
    (((((((num 48).neg).mul (ha.mul hc)).mul (hd.mul (hp.mul (hw.pow 2)))).mul (hβ.pow 1)).add
    (((num 22).mul hM).mul (ha.mul (hx.pow 4)))).add
    ((((num 308).mul ha).mul (hd.mul (hz.mul (hx.pow 3)))).add
    ((((num 214).mul ha).mul (hp.mul (hr.mul (hx.pow 3)))).add
    (((((num 60).neg).mul ha).mul ((hf.pow 2).mul (hx.pow 3))).mul (hσ.pow 1)))))).add
    (((((((num 72).mul ha).mul ((hq.pow 2).mul (hx.pow 3))).mul (hσ.pow 1)).add
    ((((num 72).neg).mul ha).mul (hf.mul ((hd.pow 2).mul (hx.pow 2))))).add
    ((((num 666).mul (ha.mul hd)).mul (hp.mul (hq.mul (hx.pow 2)))).add
    ((((num 174).neg).mul ha).mul (hf.mul ((hp.pow 2).mul (hx.pow 2)))))).add
    ((((((num 288).neg).mul ha).mul (hc.mul (hx.mul (hd.pow 2)))).add
    (((num 84).mul ha).mul (hc.mul (hx.mul (hp.pow 2))))).add
    (((((num 48).neg).mul (ha.mul hc)).mul (hd.mul (hp.mul hy))).add
    ((((num 2).mul he).mul ((hd.pow 3).mul (hx.pow 3))).add
    (((num 1977).mul hd).mul (he.mul ((hp.pow 2).mul (hx.pow 3)))))))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86B0 eval86B0
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^5*τ^4*σ⁻¹*(((2*e)*((d^3)*(x^3)))+((1977*d)*(e*((p^2)*(x^3)))))) * (mul_inv_cancel₀ _nb) - (β^5*τ^4*σ⁻¹*((((-60)*a)*((f^2)*(x^3)))+((72*a)*((q^2)*(x^3))))) * (mul_inv_cancel₀ _ns)

theorem carry86B1 {F : Type} [Field F] {J : ValuationSubring F}
    {β τ σ a x d p c f q z r M N L e : F} { a₀ x₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ L₀ e₀ σ₀ : ResidueField J }
    (_nb : β ≠ 0) (_ns : σ ≠ 0)
    (ha : Reduces J (a) a₀)
    (hx : Reduces J (β*x) x₀)
    (hd : Reduces J (τ*β*d) d₀)
    (hp : Reduces J (τ*β*p) p₀)
    (hc : Reduces J (τ^2*β^2*c/σ) c₀)
    (hf : Reduces J (τ^2*β*f/σ) f₀)
    (hq : Reduces J (τ^2*β*q/σ) q₀)
    (hz : Reduces J (τ^3*β*z/σ) z₀)
    (hr : Reduces J (τ^3*β*r/σ) r₀)
    (hM : Reduces J (τ^4*β*M/σ) M₀)
    (hN : Reduces J (τ^4*β*N/σ) N₀)
    (hL : Reduces J (τ^5*β*L/σ) L₀)
    (he : Reduces J (τ*e/β/σ) e₀)
    (hσ : Reduces J (σ) σ₀)
    : Reduces J (β^5 * τ^5 * raw86B1 a x d p c f q z r M N L e / σ)
      (eval86B1 a₀ x₀ d₀ p₀ c₀ f₀ q₀ z₀ r₀ M₀ N₀ L₀ e₀ σ₀) := by
  have num (n : ℕ) : Reduces J (n:F) n := ⟨(n:J),map_natCast J.subtype _,map_natCast _ _⟩
  have hh := (((((((num 22).mul hL).mul (ha.mul (hx.pow 4))).add
    (((num 396).mul hM).mul (ha.mul (hd.mul (hx.pow 3))))).add
    ((((num 278).mul hN).mul (ha.mul (hp.mul (hx.pow 3)))).add
    (((((num 188).mul ha).mul (hf.mul (hz.mul (hx.pow 3)))).mul (hσ.pow 1)).add
    ((((num 358).mul ha).mul (hq.mul (hr.mul (hx.pow 3)))).mul (hσ.pow 1))))).add
    (((((num 852).mul ha).mul (hz.mul ((hd.pow 2).mul (hx.pow 2)))).add
    (((num 1858).mul (ha.mul hd)).mul (hp.mul (hr.mul (hx.pow 2))))).add
    ((((((num 324).neg).mul ha).mul (hd.mul ((hf.pow 2).mul (hx.pow 2)))).mul (hσ.pow 1)).add
    (((((num 882).mul ha).mul (hd.mul ((hq.pow 2).mul (hx.pow 2)))).mul (hσ.pow 1)).add
    ((((num 168).neg).mul ha).mul (hz.mul ((hp.pow 2).mul (hx.pow 2)))))))).add
    (((((((num 438).mul (ha.mul hf)).mul (hp.mul (hq.mul (hx.pow 2)))).mul (hσ.pow 1)).add
    ((((num 1296).neg).mul ha).mul (hf.mul (hx.mul (hd.pow 3))))).add
    ((((num 1134).mul (ha.mul hp)).mul (hq.mul (hx.mul (hd.pow 2)))).add
    (((((num 858).neg).mul (ha.mul hd)).mul (hf.mul (hx.mul (hp.pow 2)))).add
    (((num 1248).mul ha).mul (hq.mul (hx.mul (hp.pow 3))))))).add
    ((((((num 288).neg).mul ha).mul (hc.mul (hd.pow 3))).add
    (((num 36).mul ha).mul (hc.mul (hd.mul (hp.pow 2))))).add
    ((((num 726).mul he).mul ((hd.pow 4).mul (hx.pow 2))).add
    ((((num 8447).mul he).mul ((hd.pow 2).mul ((hp.pow 2).mul (hx.pow 2)))).add
    (((num 1824).mul he).mul ((hp.pow 4).mul (hx.pow 2))))))))
  simp only [Nat.cast_ofNat] at hh
  unfold raw86B1 eval86B1
  convert hh using 1
  simp only [div_eq_mul_inv]
  linear_combination -(β^5*τ^5*σ⁻¹*(((726*e)*((d^4)*(x^2)))+(((1824*e)*((p^4)*(x^2)))+((8447*e)*((d^2)*((p^2)*(x^2))))))) * (mul_inv_cancel₀ _nb) - (β^5*τ^5*σ⁻¹*(((((-324)*a)*(d*((f^2)*(x^2))))+((188*a)*(f*(z*(x^3)))))+(((358*a)*(q*(r*(x^3))))+(((882*a)*(d*((q^2)*(x^2))))+((438*(a*f))*(p*(q*(x^2)))))))) * (mul_inv_cancel₀ _ns)

end QSR.Integration.Ord.AxisField.Lower
