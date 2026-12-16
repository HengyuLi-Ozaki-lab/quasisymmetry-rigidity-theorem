import JetGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 240000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}

noncomputable def drive (b : ℝ) : Derivation ℂ K K := realInclusion b • δ

theorem rate (b : ℝ) (y : K) : drive b y=realInclusion b*δ y := rfl
theorem stay (b a : ℝ) : drive b (realInclusion a)=0 :=
  Derivation.map_algebraMap (drive b) (a:ℂ)
theorem rate1 (b : ℝ) (y : K) :
    drive b (realInclusion b*y)=realInclusion b^2*δ y := by
  rw [Derivation.leibniz,stay,rate,smul_eq_mul,smul_eq_mul];ring
theorem rate2 (b : ℝ) (y : K) :
    drive b (drive b (realInclusion b*y))=realInclusion b^3*δ (δ y) := by
  rw [rate1,pow_two,Derivation.leibniz,Derivation.leibniz,stay,rate]
  simp only [smul_eq_mul];ring

theorem shearHere (h : Ready u m) :
    δ (mass h)=2*X h*mass h-P h+realInclusion m.a*(realInclusion m.lam-2*torque h) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have l : δ (W h)+q68 h+W h^2=
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2) := shear_law h
  rw [dm,P_expand]
  unfold U₀
  field_simp at l ⊢
  apply mul_right_cancel₀ (pow_ne_zero 4 nk)
  linear_combination l

theorem tau {E : Type} [_root_.Field E] [CharZero E]
    (a b l N A T J x s X Y G τ P : E) (na : a≠0) (nb : b≠0)
    (es : s^2=a*b^3*cap T J x)
    (ey : 4*b^3*Y=A*x*s)
    (ex : b*X*quad T J x=N*(x+T)*s)
    (ep : 2*b*P=A*a*(x+(1-2*T)*J))
    (eg : 4*b^4*G=A*N*(a*b^3)*(cap T J x+x*wave T x))
    (gh : G=2*X*Y-P+a*(l-2*τ)) :
    b*τ*quad T J x=tau0 N (b*l) A T J x := by
  apply mul_left_cancel₀ (show 8*(a*b^3)≠0 from
    mul_ne_zero (by norm_num) (mul_ne_zero na (pow_ne_zero 3 nb)))
  unfold tau0 base
  linear_combination 4*b^4*quad T J x*gh - quad T J x*eg +
    8*b^3*Y*ex + 2*N*(x+T)*s*ey - 2*b^3*quad T J x*ep + 2*N*A*x*(x+T)*es

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
