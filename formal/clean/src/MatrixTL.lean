import RankTL
import SceneTL
import ReadTL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTL
open FaceZ





variable {F : Type} [Field F] [CharZero F]
variable {a b l K0 p q r m2 f2 χ t X0 d A B₀ C : F}

noncomputable def rA (χ t d : F) :=
  d*(4*χ*d+8*χ-32*d^2+16*d+40*t^2+320)+2*(40*t^2+160)
noncomputable def rC (t d : F) := d*(16*d^2-8*d-80)*t
noncomputable def hA (χ t d : F) :=
  d*(2*χ*d-32*χ+4*d^3-38*d^2+120*d-20*t^2-16)*t+58*χ*t
noncomputable def hC (χ t d : F) :=
  d*(-χ*d^2+29*χ+8*d^3-8*d^2*t^2-108*d^2+30*d*t^2+360*d-48*t^2-64)
noncomputable def det (χ t d : F) := rA χ t d*hC χ t d-rC t d*hA χ t d

theorem Chart.map (z : Chart χ t X0) {G : Type} [Field G] (φ : F →+* G) :
    Chart (φ χ) (φ t) (φ X0) := by
  rcases z with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,e,rfl⟩
  · left
    simp only [map_zero,map_neg,map_ofNat,map_div₀,and_self]
  · right;left
    simp only [map_zero,map_neg,map_ofNat,map_div₀,and_self]
  right;right
  rw [←map_pow,e]
  simp only [map_zero,map_neg,map_ofNat,map_div₀,and_self]

theorem label (z : Chart χ t X0) : χ*(X0+12)+40*t^2+160=0 ∧ χ≠0 := by
  rcases z with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,e,rfl⟩
  · norm_num
  · norm_num
  rw [e]
  norm_num

theorem nonzero (z : Chart χ t X0) (pd : PosIW1i d) (n5 : d≠5) : det χ t d≠0 := by
  have n := nonzeroIW1i pd
  have n2 : d+2≠0 := by
    obtain ⟨v,hv,rfl⟩ := pd
    exact_mod_cast (show v+2≠0 by positivity)
  have n3 : d+3≠0 := by
    obtain ⟨v,hv,rfl⟩ := pd
    exact_mod_cast (show v+3≠0 by positivity)
  unfold det rA hC hA rC
  intro f
  rcases z with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,e,_⟩
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n (sub_ne_zero.mpr n5)) n2)
      (root1 pd)) (root0 pd)
    linear_combination -f/4
  · apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n n2) n3) (root3 pd)) (root2 pd)
    linear_combination -25*f/4
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 n) n2) n3) (root4 pd)
  linear_combination (4590507/57904)*f-
    ((4590507/57904)*(16*d*(d+2)*(-14844*d^5+237504*d^4-863129*d^3-1645236*d^2+
       92775*d*t^2+9104845*d-445320*t^2-593760)/3711))*e

theorem rows (z : Chart χ t X0) (na : a≠0) (profile : a*X0-4*a*p+2*b*r+a*b*l=0)
    (u : d*B₀=2*χ*A) (x : stepR a b l p q r χ t d A B₀ C 0=0)
    (y : stepH a b l K0 p q r m2 f2 χ t d A B₀ C 0=0) :
    rA χ t d*A+rC t d*C=0 ∧ hA χ t d*A+hC χ t d*C=0 := by
  obtain ⟨v,nc⟩ := label z
  unfold stepR at x
  unfold stepH at y
  unfold rA hC hA rC
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero na nc)
    rw [mul_zero]
    linear_combination d*x-2*d*B₀*χ*profile+2*d*B₀*a*v-a*(40*t^2+160)*u
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:F)≠0) (pow_ne_zero 2 na))
  rw [mul_zero]
  linear_combination d*y-116*a^2*t*u

theorem vanish (z : Chart χ t X0) (na : a≠0) (profile : a*X0-4*a*p+2*b*r+a*b*l=0)
    (pd : PosIW1i d) (n5 : d≠5)
    (u : d*B₀=2*χ*A) (x : stepR a b l p q r χ t d A B₀ C 0=0)
    (y : stepH a b l K0 p q r m2 f2 χ t d A B₀ C 0=0) :
    A=0 ∧ B₀=0 ∧ C=0 := by
  obtain ⟨x0,y0⟩ := rows z na profile u x y
  have n := nonzero z pd n5
  have a0 : A=0 := by
    apply mul_left_cancel₀ n
    rw [mul_zero]
    unfold det
    linear_combination hC χ t d*x0-rC t d*y0
  have c0 : C=0 := by
    apply mul_left_cancel₀ n
    rw [mul_zero]
    unfold det
    linear_combination rA χ t d*y0-hA χ t d*x0
  rw [a0,mul_zero] at u
  exact ⟨a0,(mul_eq_zero.mp u).resolve_left (nonzeroIW1i pd),c0⟩

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
