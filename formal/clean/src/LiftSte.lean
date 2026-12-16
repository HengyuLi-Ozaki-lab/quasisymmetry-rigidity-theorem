import ModelStd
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
namespace Flat

variable {x t T : K}
noncomputable def drift (x z : K) : K := x*δ z
theorem drift_mul (x a b : K) : drift x (a*b)=drift x a*b+a*drift x b := by
  rw [drift,Derivation.leibniz,smul_eq_mul,smul_eq_mul,drift,drift];ring

theorem drift_sum (x a b : K) : drift x (a+b)=drift x a+drift x b := by
  simp only [drift,map_add,mul_add]
theorem drift_sub (x a b : K) : drift x (a-b)=drift x a-drift x b := by
  simp only [drift,map_sub,mul_sub]
theorem drift_pow (x a : K) : drift x (a^2)=2*a*drift x a := by
  rw [drift,dsq,drift];ring
theorem drift_div (x a : K) (i : ℕ) [i.AtLeastTwo] :
    drift x (a/(OfNat.ofNat i:K))=drift x a/OfNat.ofNat i := by
  rw [div_eq_mul_inv,drift_mul,show drift x ((OfNat.ofNat i:K)⁻¹)=x*δ ((OfNat.ofNat i:K)⁻¹) from rfl,
    Derivation.leibniz_inv,d₂ i,smul_zero,mul_zero,mul_zero,add_zero,div_eq_mul_inv]

section
variable {F : Type} [_root_.Field F]
noncomputable def H (x t T : F) := Q x t*T/2
noncomputable def J (x t c : F) := c*M1 x t*Q x t/8
noncomputable def H1 (x t T c : F) := (Q1 x t*H x t T*T+Q x t*J x t c)/2
noncomputable def J1 (x t T c : F) :=
  c*((-(2*H x t T))*Q x t+M1 x t*(Q1 x t*H x t T))/8
noncomputable def H2 (x t T c : F) :=
  (2*H x t T^2*T+Q1 x t*H1 x t T c*T+2*Q1 x t*H x t T*J x t c+Q x t*J1 x t T c)/2
noncomputable def xOne (x t T c : F) := x*H1 x t T c-2*H x t T^2
noncomputable def xTwo (x t T c : F) :=
  x^2*H2 x t T c-7*x*H x t T*H1 x t T c+8*H x t T^3
noncomputable def tauAmp (c b t : F) := c*b*(27*t+14)/8
end

theorem Conic.s (g : Conic h x t T) : drift x x=H x t T := by
  unfold drift H
  linear_combination g.dx/2
theorem Conic.tangent (g : Conic h x t T) : drift x T=J x t (q68 h) := by
  unfold drift J
  linear_combination g.dT/8
theorem Conic.fixT (g : Conic h x t T) : drift x t=0 := by rw [drift,g.dt,mul_zero]
theorem fixC (h : Ready u m) (x : K) : drift x (q68 h)=0 := by rw [drift,qzero,mul_zero]
theorem fixN (x : K) (i : ℕ) [i.AtLeastTwo] : drift x (OfNat.ofNat i)=0 := by
  rw [drift,d₂ i,mul_zero]

theorem Conic.quad (g : Conic h x t T) : drift x (Q x t)=Q1 x t*H x t T := by
  simp only [Q,drift_sum,drift_sub,drift_mul,drift_pow,g.s,g.fixT,fixN x 2,Q1];ring

theorem Conic.hOne (g : Conic h x t T) :
    drift x (H x t T)=H1 x t T (q68 h) := by
  rw [H,drift_div x _ 2,drift_mul,g.quad,g.tangent];rfl

theorem Conic.jOne (g : Conic h x t T) : drift x (J x t (q68 h))=J1 x t T (q68 h) := by
  have i : drift x (M1 x t)= -(2*H x t T) := by
    have n : drift x (-2)=0 := by rw [drift,map_neg,twoD,neg_zero,mul_zero]
    simp only [M1,drift_sum,drift_sub,drift_mul,g.s,g.fixT,fixN x 2,fixN x 4,n]
    ring
  rw [J,drift_div x _ 8,drift_mul,drift_mul,fixC,i,g.quad,J1]
  ring

theorem Conic.hTwo (g : Conic h x t T) : drift x (H1 x t T (q68 h))=H2 x t T (q68 h) := by
  have i : drift x (Q1 x t)=2*H x t T := by
    simp only [Q1,drift_sum,drift_sub,drift_mul,g.s,g.fixT,fixN x 2];ring
  simp only [H1,drift_div x _ 2,drift_sum,drift_mul,i,g.quad,g.hOne,g.tangent,g.jOne]
  unfold H2 H1
  ring

theorem lift (x y A D : K) (e : x^2*y=A) (d : drift x A=D) :
    x^4*δ y=x*D-2*drift x x*A := by
  rw [←e] at d
  rw [drift_mul,drift_pow,show drift x y=x*δ y from rfl] at d
  rw [←e]
  linear_combination x*d

theorem extend (x y A D : K) (e : x^4*y=A) (d : drift x A=D) :
    x^6*δ y=x*D-4*drift x x*A := by
  rw [←e,show x^4=(x^2)^2 by ring,drift_mul,drift_pow,drift_pow,show drift x y=x*δ y from rfl] at d
  rw [←e]
  linear_combination x*d

theorem Conic.Xone (g : Conic h x t T) : x^4*δ (X h)=xOne x t T (q68 h) := by
  rw [lift _ _ _ _ g.Xeq g.hOne,g.s]
  unfold xOne H
  ring

theorem Conic.Xtwo (g : Conic h x t T) : x^6*δ (δ (X h))=xTwo x t T (q68 h) := by
  rw [extend _ _ _ _ g.Xone rfl,g.s]
  simp only [xOne,xTwo,drift_sub,drift_mul,drift_pow,g.hTwo,g.hOne,g.s,fixN x 2]
  ring

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
