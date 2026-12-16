import NormW0h
import ElimW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 74000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem cleanReal0h {b : ℝ} (hb : realInclusion b = k h)
    (z : Term55) (c : clean0e z = true) :
    ∃ a : ℝ, realInclusion a = read55 h r z := by
  induction z with
  | atom n =>
    change decide (n=0 ∨ (2 ≤ n ∧ n ≤ 16)) = true at c
    rcases of_decide_eq_true c with rfl|⟨lo,hi⟩
    · exact ⟨b,hb⟩
    interval_cases n <;> exact ⟨_,rfl⟩
  | lit n => exact ⟨n,map_natCast _ _⟩
  | add _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨x,e⟩ := a u
    obtain ⟨y,f⟩ := b v
    exact ⟨x+y,by rw [map_add,e,f];rfl⟩
  | mul _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨x,e⟩ := a u
    obtain ⟨y,f⟩ := b v
    exact ⟨x*y,by rw [map_mul,e,f];rfl⟩
  | neg _ a =>
    obtain ⟨x,e⟩ := a c
    exact ⟨-x,by rw [map_neg,e];rfl⟩
  | pow _ n a =>
    obtain ⟨x,e⟩ := a c
    exact ⟨x^n,by rw [map_pow,e];rfl⟩
  | _ => exact False.elim (Bool.false_ne_true c)

theorem fieldRow0h (rows : FieldRows h r) (k₀ S t p q : ℝ)
    (hk : realInclusion k₀ = k h) (nk : k₀ ≠ 0) (ns : S ≠ 0)
    (ha : m.a=S*k₀^2) (hl : m.lam=t*S) (hz : r.p₂ 1=0)
    (hq : q*S^2-m.a*m.b=0) (hp : p*S^2-k₀^2=0)
    (pr : 8*profileN0g r m.a m.b m.lam k₀+5*(m.a:ℂ)*(k₀:ℂ)^2-21*(m.a:ℂ)*(m.lam:ℂ)^2=0)
    (T w v z : K) (hU : U h=realInclusion S^2*(T+(realInclusion t/2-1)))
    (hW : W h=realInclusion S*w)
    (hv : δ (U h)=realInclusion S^3*v)
    (hZ : δ (δ (U h))=realInclusion S^4*z) :
    ∃ c : ℝ, 16*T*z+16*v^2+(40*T-24)*w*v+
      (-8*T^2+32*T+realInclusion (u0h t p q))*w^2+
      (-24*T^3+realInclusion (e0h t q)*T^2+realInclusion (b0h t p q)*T+realInclusion c)=0 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have dk : δ (k h)=0 := by rw [←hk];exact δ.map_algebraMap _
  have eq := physical0d h r rows dk
  obtain ⟨a₉,h₉⟩ := cleanReal0h h r hk c9W0d (by decide +kernel)
  let c := a₉/(k₀^12*S^6)
  have hc : read55 h r c9W0d = k h^12*realInclusion S^6*realInclusion c := by
    rw [←h₉,←hk,←map_pow,←map_pow,←map_mul,←map_mul,mul_div_cancel₀ _ (mul_ne_zero
      (pow_ne_zero _ nk) (pow_ne_zero _ ns))]
  dsimp only at eq
  have c0 : read55 h r c0W0d = (((((16:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+(((((8:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10))) := rfl
  have c1 : read55 h r c1W0d = (((((((((-((4:ℕ):K))*((realInclusion m.a)^2))*((k h)^10))+((((16:ℕ):K)*((realInclusion m.a)^4))*((k h)^4)))+((((-((16:ℕ):K))*(realInclusion m.lam))*((realInclusion m.a)^3))*((k h)^6)))+((((-((4:ℕ):K))*(realInclusion (r.p₂ 0)))*((realInclusion m.a)^2))*((k h)^10)))+(((((28:ℕ):K)*(realInclusion m.b))*((realInclusion m.a)^3))*((k h)^8)))+((((realInclusion m.b)*(realInclusion m.lam))*((realInclusion m.a)^2))*((k h)^10)))+((((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((k h)^10))) := rfl
  have c2 : read55 h r c2W0d = ((((-((12:ℕ):K))*(realInclusion m.a))*(realInclusion (r.p₂ 1)))*((k h)^10)) := rfl
  have c3 : read55 h r c3W0d = (((((16:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+((((-((20:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10))) := rfl
  have c4 : read55 h r c4W0d = ((((((-((6:ℕ):K))*(realInclusion m.b))*(realInclusion (r.p₂ 1)))*((realInclusion m.a)^2))*((k h)^10))+((((((6:ℕ):K)*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))*((realInclusion m.a)^2))*((k h)^8))) := rfl
  have c5 : read55 h r c5W0d = ((-((24:ℕ):K))*((k h)^12)) := rfl
  have c6 : read55 h r c6W0d = ((((((24:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+(((((4:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^12)))+(((((28:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10))) := rfl
  have c7 : read55 h r c7W0d = ((((((((((-((16:ℕ):K))*((realInclusion m.a)^2))*((k h)^10))+((((48:ℕ):K)*((realInclusion m.a)^4))*((k h)^4)))+((((-((40:ℕ):K))*(realInclusion m.lam))*((realInclusion m.a)^3))*((k h)^6)))+((((-((8:ℕ):K))*((realInclusion m.a)^2))*((k h)^8))*((realInclusion m.lam)^2)))+(((((16:ℕ):K)*(realInclusion (r.p₂ 0)))*((realInclusion m.a)^2))*((k h)^10)))+(((((80:ℕ):K)*(realInclusion m.b))*((realInclusion m.a)^3))*((k h)^8)))+(((((-((8:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((k h)^10)))+(((((-((8:ℕ):K))*(realInclusion m.b))*(realInclusion m.lam))*((realInclusion m.a)^2))*((k h)^10))) := rfl
  have c8 : read55 h r c8W0d = (((((16:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+((((-((8:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10))) := rfl
  rw [c0,c1,c2,c3,c4,c5,c6,c7,c8,hc,hZ,hv,hU,hW,←hk] at eq
  push_cast at eq
  have eq₁ := congrArg realInclusion ha
  have eq₂ := congrArg realInclusion hl
  have eq₃ := congrArg realInclusion hz
  have eq₄ := congrArg realInclusion hq
  have eq₅ := congrArg realInclusion hp
  have eq₆ := congrArg (algebraMap ℂ K) pr
  unfold profileN0g at eq₆
  simp only [map_mul,map_add,map_pow,map_sub,map_one,map_zero,map_neg,map_ofNat] at eq₁ eq₂ eq₃ eq₄ eq₅ eq₆
  have out := normalize0h (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
    (realInclusion k₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (realInclusion S) (realInclusion t) (realInclusion p) (realInclusion q) T w v z
    (realInclusion c) ((map_ne_zero _).mpr nk) ((map_ne_zero _).mpr ns)
    eq₁ eq₂ eq₃ eq₄ eq₅ eq₆ eq
  refine ⟨term0h t p q c,?_⟩
  simp only [u0h,e0h,b0h,term0h,map_mul,map_add,map_pow,map_sub,map_one,map_zero,map_neg,
    map_ofNat,map_div₀]
  exact out

end QSR.Integration.Ord.AxisField.Lower
