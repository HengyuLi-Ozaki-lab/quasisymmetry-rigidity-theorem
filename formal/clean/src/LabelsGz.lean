import DefsGz
import CenterTc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionGz
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe FastGf PackT
open ReadingTi ReadingTi.Reader
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 980000000
set_option maxRecDepth 380000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}

noncomputable def env (m : Mark Ω B Ψ) (r : Remaining) (w t M N A : ℂ) :=
  assign m.a t w m.lam r.K₀ M N A (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)

variable {w t M N A : ℂ}

theorem nz (m : Mark Ω B Ψ) (r : Remaining) (w t M N A : ℂ)
    (nw : w≠0) : basis (env m r w t M N A)≠0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr m.a_ne) nw

theorem identity {u v : ℂ} (s : u=v) : c u=c v := congrArg c s

theorem labelsLo (h : Ready u m) (r : Remaining) (w t M N A : ℂ)
    (o : OneTc m r) (hq : r.p₂ 1=0) (sq : w^2= -(m.a:ℂ)*m.b)
    (e : tcE m r=-1) (i : ℕ) (il : 1≤ i) (iu : i≤14) :
    c (FastGe.eval (env m r w t M N A) (paramLo i))=readW0q h r (coord i) := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have de : Bound0y.diff m r=-4 := by unfold tcE at e;linear_combination 6*e
  have be : tbB m r=8/3 := by
    have v := o.1.2
    rw [de] at v
    linarith only [v]
  have d₁ := congrArg Complex.ofReal de
  have b₁ := congrArg Complex.ofReal be
  unfold Bound0y.diff at d₁
  unfold tbB at b₁
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one] at d₁ b₁
  interval_cases i
  · rfl
  · change c (((-(w^2)) / (m.a:ℂ)))=c (m.b:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    field_simp
    <;> ring
  · rfl
  · rfl
  · change c ((((-((8:ℕ):ℂ)) / ((3:ℕ):ℂ)) - (((m.lam:ℂ) * (w^2)) / (((2:ℕ):ℂ) * (m.a:ℂ)))))=c (r.p₂ 0:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans (-8/3:ℂ) + (m.b:ℂ)*m.lam/2
    · field_simp
      <;> ring
    · linear_combination -d₁-b₁/2
  · change c (((0:ℕ):ℂ))=c (r.p₂ 1:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    rw [hq,Complex.ofReal_zero]
  · change c (((((-((4:ℕ):ℂ)) * ((m.a:ℂ)^2)) / (((3:ℕ):ℂ) * (w^2))) + (((m.a:ℂ) * (m.lam:ℂ)) / ((2:ℕ):ℂ))))=c (r.p₂ 2:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans (m.a:ℂ)*m.lam/2+(8/3:ℂ)*m.a/(2*m.b)
    · field_simp
      <;> ring
    · rw [←b₁]
      field_simp
      <;> ring
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem labelsHi (h : Ready u m) (r : Remaining) (w t M N A : ℂ)
    (o : OneTc m r) (hq : r.p₂ 1=0) (sq : w^2= -(m.a:ℂ)*m.b)
    (e : tcE m r=-1/4) (i : ℕ) (il : 1≤ i) (iu : i≤14) :
    c (FastGe.eval (env m r w t M N A) (paramHi i))=readW0q h r (coord i) := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have de : Bound0y.diff m r=1/2 := by unfold tcE at e;linear_combination 6*e
  have be : tbB m r=-13/6 := by
    have v := o.1.2
    rw [de] at v
    linarith only [v]
  have d₁ := congrArg Complex.ofReal de
  have b₁ := congrArg Complex.ofReal be
  unfold Bound0y.diff at d₁
  unfold tbB at b₁
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_one] at d₁ b₁

  have me : Label0z.M m r=10/3 := by rw [o.2.2.2,be,e];norm_num
  have fe : tcF m r=9/4 := by rw [o.2.2.1,e];norm_num
  have m₀ := congrArg Complex.ofReal me
  have f₀ := congrArg Complex.ofReal fe
  have d₀ := congrArg Complex.ofReal o.2.1
  unfold Label0z.M at m₀
  unfold tcF Label0z.F at f₀
  unfold Label0z.D at d₀
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_zero] at m₀ f₀ d₀
  interval_cases i
  · rfl
  · change c (((-(w^2)) / (m.a:ℂ)))=c (m.b:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    field_simp
    <;> ring
  · rfl
  · rfl
  · change c ((((-((7:ℕ):ℂ)) / ((12:ℕ):ℂ)) - (((m.lam:ℂ) * (w^2)) / (((2:ℕ):ℂ) * (m.a:ℂ)))))=c (r.p₂ 0:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans (-7/12:ℂ) + (m.b:ℂ)*m.lam/2
    · field_simp
      <;> ring
    · linear_combination -d₁-b₁/2
  · change c (((0:ℕ):ℂ))=c (r.p₂ 1:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    rw [hq,Complex.ofReal_zero]
  · change c ((((((13:ℕ):ℂ) * ((m.a:ℂ)^2)) / (((12:ℕ):ℂ) * (w^2))) + (((m.a:ℂ) * (m.lam:ℂ)) / ((2:ℕ):ℂ))))=c (r.p₂ 2:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans (m.a:ℂ)*m.lam/2+(-13/6:ℂ)*m.a/(2*m.b)
    · field_simp
      <;> ring
    · rw [←b₁]
      field_simp
      <;> ring
  · change c ((((((5:ℕ):ℂ) / ((3:ℕ):ℂ)) - (((w^2) * ((r.K₀:ℂ) - (m.lam:ℂ))) / (((2:ℕ):ℂ) * (m.a:ℂ)))) + (((r.m₂ 2:ℂ) * (w^2)) / ((m.a:ℂ)^2))))=c (r.m₂ 0:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans (5/3:ℂ) + (m.b:ℂ)*((r.K₀:ℂ)-m.lam)/2-(r.m₂ 2:ℂ)*m.b/m.a
    · field_simp
      <;> ring
    · linear_combination -m₀/2
  · rfl
  · rfl
  · change c ((((((((r.K₀:ℂ) * (w^2)) / (((2:ℕ):ℂ) * (m.a:ℂ))) + (((43:ℕ):ℂ) / ((8:ℕ):ℂ))) - (((((3:ℕ):ℂ) * (w^2)) * ((r.K₀:ℂ) - (m.lam:ℂ))) / (((2:ℕ):ℂ) * (m.a:ℂ)))) - (((r.f₃ 2:ℂ) * (w^2)) / ((m.a:ℂ)^2))) + (((((6:ℕ):ℂ) * (r.m₂ 2:ℂ)) * (w^2)) / ((m.a:ℂ)^2))))=c (r.f₃ 0:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans -(r.K₀:ℂ)*m.b/2+43/8+3*(m.b:ℂ)*((r.K₀:ℂ)-m.lam)/2+
        (r.f₃ 2:ℂ)*m.b/m.a-6*(r.m₂ 2:ℂ)*m.b/m.a
    · field_simp [na]
      <;> ring_nf
      <;> field_simp [na]
      <;> ring
    · linear_combination -f₀/6-3*m₀/2
  · change c (((((3:ℕ):ℂ) * (r.m₂ 1:ℂ)) - (((r.f₃ 3:ℂ) * (w^2)) / ((m.a:ℂ)^2))))=c (r.f₃ 1:ℂ)
    apply identity
    simp only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sq]
    trans 3*(r.m₂ 1:ℂ)+(m.b:ℂ)/m.a*r.f₃ 3
    · field_simp
      <;> ring
    · linear_combination -d₀
  · rfl
  · rfl

end QSR.Integration.Ord.AxisField.Lower.FractionGz
