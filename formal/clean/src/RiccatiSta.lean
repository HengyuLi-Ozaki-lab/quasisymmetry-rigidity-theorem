import GroundSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

variable {d A : K}

theorem relY (h : Ready u m) : valY h=sqU h*W h := by
  unfold valY sqU mass U₀
  ring

theorem form (h : Ready u m) :
    (sqU h)^2*(2*W h^2+q68 h)=
      4*q68 h*(point h+1)*sqU h-2*q68 h*normA h := by
  have g := nz h
  unfold sqU normA
  have n : U₀ h ≠ 0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have p := scaled h
  field_simp at p ⊢
  <;> linear_combination -2*(q68 h)^4*p

theorem speedLaw (h : Ready u m) :
    2*sqU h*δ (W h)=q68 h*(-sqU h-4*(point h+1)+2*drive h) := by
  have g := nz h
  have n : U₀ h ≠ 0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have p := scaled h
  have law : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/U₀ h-(realInclusion m.a)^2/(U₀ h)^2-
        2*(realInclusion m.a*torque h/U₀ h) := by
    rw [U₀,←pow_mul]
    exact shear_law h
  unfold sqU drive
  field_simp at p law ⊢
  apply mul_left_cancel₀ (pow_ne_zero 3 n)
  linear_combination (U₀ h)^2*(q68 h)^3*p+4*(q68 h)^3*law

noncomputable def denom {E : Type} [_root_.Field E] (x d A : E) :=
  x^4+2*x^3+(2*d-2*A)*x-d^2

theorem link {F : Type} [_root_.Field F] [CharZero F]
    (x y D c A p w z : F)
    (nc : c≠0)
    (r : (x^2+D)^2*(2*w^2+c)=4*c*(x+1)*(x^2+D)-2*c*A)
    (s : 2*(x^2+D)*z=c*(-(x^2+D)-4*(x+1)+2*p))
    (t : 2*(x^2+D)*(2*x*y)*(2*w^2+c)+(x^2+D)^2*(4*w*z)=
      4*c*y*(x^2+D)+4*c*(x+1)*(2*x*y)) :
    denom x D A*(2*y)=(x^2+D)*w*(x^2+D)*(x^2+D+4*x+4-2*p) := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F)≠0) nc)
  unfold denom
  linear_combination (x^2+D)*t-4*x*y*r-2*(x^2+D)^2*w*s

theorem dsq (x : K) : δ (x^2)=2*x*δ x := by
  rw [pow_two,Derivation.leibniz,smul_eq_mul]
  ring

theorem constantA (h : Ready u m) : δ (normA h)=0 := by
  unfold normA
  simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz_pow,
    d₂ 4,Derivation.map_algebraMap,qzero,show δ (realInclusion m.a)=0 from
      Derivation.map_algebraMap δ (m.a:ℂ),smul_zero,add_zero]

theorem ode (h : Ready u m) (eq : sqU h=point h^2+d) (dd : δ d=0) :
    denom (point h) d (normA h)*(2*δ (point h)) =
      valY h*sqU h*(sqU h+4*point h+4-2*drive h) := by
  rw [relY,eq]
  apply link _ _ _ _ _ _ _ _ (nz h) (by have s := form h; rwa [eq] at s)
    (by have s := speedLaw h; rwa [eq] at s)
  have y := congrArg δ (form h)
  simp only [map_sub,map_add,Derivation.leibniz,smul_eq_mul,d₂ 2,d₂ 4,dsq,qzero,
    constantA,Derivation.map_one_eq_zero,eq,dd,zero_mul,mul_zero,add_zero,zero_add,sub_zero] at y
  linear_combination y

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
