import FaceN1p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {F : Type} [Field F] {a c l p6 p8 D K1 B X1 X2 X3 X4 Z T Q N1 e H M : F}

theorem applyN1p (nz : Z≠0)
    (eq : 0= -30*B^2*Z^3 + 78*B*T*Z^2 + e*H +
      D*tailH2W0k a D B X1 X2 X3 X4 Z T Q N1 +
      K1*tailH3W0k a c l p6 p8 K1 B X1 X2 Z T Q + M*tailH4W0k Z) :
    -30*B^2*Z^2+78*B*T*Z + e/Z*H +
      (D*tailH2W0k a D B X1 X2 X3 X4 1 (T/Z) (Q/Z) (N1/Z) +
       K1*tailH3W0k a c l p6 p8 K1 B X1 X2 1 (T/Z) (Q/Z)) + M*(30*Z^2)=0 := by
  have id := factorN1p a c l p6 p8 D K1 B X1 X2 X3 X4 1 (T/Z) (Q/Z) (N1/Z) Z
  rw [mul_one,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz] at id
  unfold tailH4W0k at eq
  apply mul_left_cancel₀ nz
  linear_combination -eq-id+H*mul_div_cancel₀ e nz

theorem stopN1p [CharZero F] {d r y z : F}
    (na : a≠0) (pr : PosIW1i r) (py : PosIW1i y)
    (p : d≠0 → r=1) (q : z≠0 → y=1) (e : z=0 ↔ d^2= -(1/4))
    (eq : faceN1p a d r y=0) : False := by
  unfold faceN1p at eq
  have t := (mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 na))
  by_cases nd : d=0
  · have nz : z≠0 := by rw [ne_eq,e,nd]; norm_num
    rw [nd,q nz] at t
    obtain ⟨s,hs,rfl⟩ := pr
    have nt : (↑(3*s+9):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at nt
    apply nt
    linear_combination t
  rw [p nd] at t
  by_cases nz : z=0
  · rw [e.mp nz] at t
    obtain ⟨s,hs,rfl⟩ := py
    have nt : (↑(s*(s+2)*(s+3)):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at nt
    apply nt
    linear_combination t
  rw [q nz] at t
  have zero : (12:F)=0 := by linear_combination t
  norm_num at zero

end QSR.Integration.Ord.AxisField.Lower
