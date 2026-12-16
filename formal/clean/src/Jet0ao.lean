import Core0an
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

structure Exact (h : Ready u m) (z : K) (r : ℝ) : Prop where
  pn : P h=realInclusion r + z
  xw : X h=W h
  dz : δ z=X h*z
  dy : δ (mass h)=realInclusion r + 3*z/2 - 2*q68 h*U₀ h

variable {z : K} {r : ℝ}

theorem Exact.xu (g : Exact h z r) : U₀ h*X h=mass h := by rw [g.xw];rfl
theorem Exact.ud (g : Exact h z r) : δ (U₀ h)=2*mass h := by rw [du,←g.xu];ring
theorem Exact.zd (g : Exact h z r) : U₀ h*δ z=mass h*z := by rw [g.dz,←g.xu];ring
theorem Exact.xd (g : Exact h z r) :
    U₀ h^2*δ (X h)=U₀ h*δ (mass h)-2*mass h^2 := by
  have t := congrArg (fun w => δ w) g.xu
  dsimp only at t
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,g.ud] at t
  linear_combination U₀ h*t - 2*mass h*g.xu

theorem Exact.v (g : Exact h z r) :
    U₀ h*V76 h=(realInclusion m.a)^2+U₀ h*z/2 := by
  rw [readVW,g.dy,vw,conic,g.pn]
  linear_combination -2*mass h*g.xu - 2*(conic h).trans (by rw [g.pn])

theorem Exact.tau (g : Exact h z r) :
    torque h=realInclusion m.lam/2-realInclusion m.a/U₀ h-z/(4*realInclusion m.a) := by
  have na := (map_ne_zero realInclusion).mpr m.a_ne
  have nu : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have t := Finite0an.shearRate h
  rw [g.dy,g.pn] at t
  have c := conic h
  rw [g.pn] at c
  field_simp
  linear_combination 4*U₀ h*t + 8*mass h*g.xu + 8*c

theorem Exact.p (g : Exact h z r) :
    U₀ h^2*δ (V76 h)= -2*(realInclusion m.a)^2*mass h+U₀ h*mass h*z/2 := by
  have t := congrArg (fun w => δ w) g.v
  dsimp only at t
  have da : δ (realInclusion m.a)=0 := Derivation.map_algebraMap δ (m.a:ℂ)
  simp only [sq,map_add,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,twoD,
    da,smul_eq_mul,g.ud] at t
  linear_combination U₀ h*t - 2*mass h*g.v + U₀ h/2*g.zd

theorem Exact.q (g : Exact h z r) :
    U₀ h^3*δ (δ (V76 h))= -2*(realInclusion m.a)^2*δ (mass h)*U₀ h+
      8*(realInclusion m.a)^2*mass h^2+
      (δ (mass h)*z*U₀ h^2-mass h^2*z*U₀ h)/2 := by
  have t := congrArg (fun w => δ w) g.p
  dsimp only at t
  have da : δ (realInclusion m.a)=0 := Derivation.map_algebraMap δ (m.a:ℂ)
  simp only [sq,map_add,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,twoD,
    map_neg,da,smul_eq_mul,g.ud] at t
  linear_combination U₀ h*t - 4*mass h*g.p + U₀ h*mass h/2*g.zd

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
