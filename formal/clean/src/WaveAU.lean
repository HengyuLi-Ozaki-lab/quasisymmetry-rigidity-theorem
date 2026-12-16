import DefsAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


structure Wave2 (O : ValuationSubring K) (η x x₀ x₁ : K) (a b c : ResidueField O) : Prop where
  first : Wave O η x x₀ a b
  lin : Reduces O x₁ b
  sec : Reduces O ((x-x₀-η*x₁)/η^2) c

variable {x y x₀ y₀ x₁ y₁ : K} {u₀ u₁ u₂ v₀ v₁ v₂ : ResidueField O}

theorem Wave2.make (ne : η≠0) (re : Reduces O η 0)
    (b : Reduces O x₀ u₀) (l : Reduces O x₁ u₁)
    (d : Reduces O ((x-x₀-η*x₁)/η^2) u₂) :
    Wave2 O η x x₀ x₁ u₀ u₁ u₂ := by
  refine ⟨Wave.make re ne b ?_,l,d⟩
  have m := (d.mul re).add l
  rw [mul_zero,zero_add,sq,←div_div,div_mul_cancel₀ _ ne,sub_div,mul_div_cancel_left₀ _ ne,
    sub_add_cancel] at m
  exact m

theorem Wave2.zero (η : K) (h : Reduces O x u₀) : Wave2 O η x x 0 u₀ 0 0 :=
  ⟨Wave.zero η h,Reduces.zero O,by rw [sub_self,mul_zero,sub_zero,zero_div];exact Reduces.zero O⟩

theorem Wave2.nat (O : ValuationSubring K) (η : K) (j : ℕ) : Wave2 O η (j:K) j 0 j 0 0 :=
  Wave2.zero η (num O j)

theorem Wave2.add (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) (b : Wave2 O η y y₀ y₁ v₀ v₁ v₂) :
    Wave2 O η (x+y) (x₀+y₀) (x₁+y₁) (u₀+v₀) (u₁+v₁) (u₂+v₂) := by
  refine ⟨a.first.add b.first,a.lin.add b.lin,?_⟩
  convert a.sec.add b.sec using 1
  ring

theorem Wave2.neg (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) :
    Wave2 O η (-x) (-x₀) (-x₁) (-u₀) (-u₁) (-u₂) := by
  refine ⟨a.first.neg,a.lin.neg,?_⟩
  convert a.sec.neg using 1
  ring

theorem Wave2.sub (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) (b : Wave2 O η y y₀ y₁ v₀ v₁ v₂) :
    Wave2 O η (x-y) (x₀-y₀) (x₁-y₁) (u₀-v₀) (u₁-v₁) (u₂-v₂) := by
  refine ⟨a.first.sub b.first,a.lin.sub b.lin,?_⟩
  convert a.sec.sub b.sec using 1
  ring

theorem Wave2.mul (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) (b : Wave2 O η y y₀ y₁ v₀ v₁ v₂) :
    Wave2 O η (x*y) (x₀*y₀) (x₁*y₀+x₀*y₁) (u₀*v₀) (u₁*v₀+u₀*v₁) (u₂*v₀+u₁*v₁+u₀*v₂) := by
  refine ⟨a.first.mul b.first,(a.lin.mul b.first.base).add (a.first.base.mul b.lin),?_⟩
  convert ((a.sec.mul b.first.base).add (a.first.slope.mul b.first.slope)).add
    (a.first.base.mul b.sec) using 1
  ring

theorem Wave2.pow2 (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) :
    Wave2 O η (x^2) (x₀^2) (2*x₀^1*x₁) (u₀^2) (2*u₀^1*u₁) (1*u₀^0*u₁^2+2*u₀^1*u₂) := by
  convert a.mul a using 1 <;> ring

theorem Wave2.pow3 (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) :
    Wave2 O η (x^3) (x₀^3) (3*x₀^2*x₁) (u₀^3) (3*u₀^2*u₁) (3*u₀^1*u₁^2+3*u₀^2*u₂) := by
  convert a.pow2.mul a using 1 <;> ring

theorem Wave2.pow4 (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) :
    Wave2 O η (x^4) (x₀^4) (4*x₀^3*x₁) (u₀^4) (4*u₀^3*u₁) (6*u₀^2*u₁^2+4*u₀^3*u₂) := by
  convert a.pow3.mul a using 1 <;> ring

theorem Wave2.pow5 (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) :
    Wave2 O η (x^5) (x₀^5) (5*x₀^4*x₁) (u₀^5) (5*u₀^4*u₁) (10*u₀^3*u₁^2+5*u₀^4*u₂) := by
  convert a.pow4.mul a using 1 <;> ring

theorem Wave2.pow6 (a : Wave2 O η x x₀ x₁ u₀ u₁ u₂) :
    Wave2 O η (x^6) (x₀^6) (6*x₀^5*x₁) (u₀^6) (6*u₀^5*u₁) (15*u₀^4*u₁^2+6*u₀^5*u₂) := by
  convert a.pow5.mul a using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
