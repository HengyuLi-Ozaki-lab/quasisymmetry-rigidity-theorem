import FaceTD
import PolynomialTD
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
namespace CommonTD
open FaceZ





def Cases {F : Type} [Field F] (R Z T X H : F) : Prop :=
  (R=1 ∧ Z≠0 ∧
    ((T=0 ∧ X= -12-160*Z^2 ∧ H= -1216*Z^2-11904*Z^4) ∨
     (T≠0 ∧ 16*T^2=29-64*Z^2 ∧ 2*X= -169 ∧ 4*H= -3161-19464*Z^2))) ∨
  (PosIW1i (1-R) ∧ Z=0 ∧
    ((T=0 ∧ X= -8*R⁻¹-4 ∧ H=0) ∨
     (T≠0 ∧ 2*(5*R⁻¹+3)*T^2=9*R⁻¹^2+14*R⁻¹+6 ∧
       (5*R⁻¹+3)*X= -4*(36*R⁻¹^3+75*R⁻¹^2+49*R⁻¹+9) ∧
       (5*R⁻¹+3)^2*H= -(5616*R⁻¹^4+16224*R⁻¹^3+17984*R⁻¹^2+9024*R⁻¹+1728))))

variable {F : Type} [Field F] [CharZero F] {R Z T X H : F}
theorem pr (p : Front R Z T X) (hr : PosIW1i R) :
    first R Z (T^2) X=0 := by
  unfold first
  rcases p with ⟨rfl,_,⟨rfl,e⟩|⟨_,e,f⟩⟩|⟨_,rfl,⟨rfl,e⟩|⟨_,e,f⟩⟩
  · linear_combination e
  · linear_combination 5*e/2+f/2
  · linear_combination R*e
  have n : 3*R+5≠0 := by
    obtain ⟨v,hv,rfl⟩ := hr
    have a : ((3*v+5:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at a
    exact a
  apply mul_left_cancel₀ n
  linear_combination 4*(R+4)*e+f

theorem resolve (p : Front R Z T X) (nr : R≠0) (hh : 18*R^2*H+term2 R Z (T^2)=0) :
    Cases R Z T X H := by
  unfold term2 at hh
  rcases p with ⟨rfl,n,v⟩|⟨u,rfl,v⟩
  · refine .inl ⟨rfl,n,?_⟩
    rcases v with ⟨rfl,e⟩|⟨nt,e,x⟩
    · exact .inl ⟨rfl,e,by linear_combination hh/18⟩
    refine .inr ⟨nt,e,x,?_⟩
    linear_combination (4*hh-6*(176*T^2+2232*Z^2+327)*e)/18
  refine .inr ⟨u,rfl,?_⟩
  rcases v with ⟨rfl,e⟩|⟨nt,e,x⟩
  · refine .inl ⟨rfl,?_,?_⟩
    · field_simp
      linear_combination e
    apply mul_left_cancel₀ (pow_ne_zero 2 nr)
    linear_combination hh/18
  refine .inr ⟨nt,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 nr)
    linear_combination e+(10*R*T^2 - 9*R*R⁻¹ - 14*R - 9)*(mul_inv_cancel₀ nr)
  · apply mul_left_cancel₀ (pow_ne_zero 3 nr)
    linear_combination x+(5*R^2*X + 144*R^2*R⁻¹^2 + 300*R^2*R⁻¹ + 196*R^2 + 144*R*R⁻¹ + 300*R + 144)*(mul_inv_cancel₀ nr)
  apply mul_left_cancel₀ (pow_ne_zero 4 nr)
  linear_combination ((3*R+5)^2*hh-96*(36*T^2*R^2+90*T^2*R+50*T^2+54*R^2+156*R+117)*e)/18+
    (25*H*R^3*R⁻¹ + 30*H*R^3 + 25*H*R^2 + 5616*R^3*R⁻¹^3 + 16224*R^3*R⁻¹^2 + 17984*R^3*R⁻¹ + 9024*R^3 + 5616*R^2*R⁻¹^2 + 16224*R^2*R⁻¹ + 17984*R^2 + 5616*R*R⁻¹ + 16224*R + 5616)*(mul_inv_cancel₀ nr)

end CommonTD
end QSR.Integration.Ord.AxisField.Lower
