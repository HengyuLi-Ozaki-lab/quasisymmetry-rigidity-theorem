import DataAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}

variable {T W L j : K} {l j₀ i : ResidueField O}

noncomputable section


theorem gradients (d : Data h O η r z x y T W L j n t w l j₀ i) :
    let v := z⁻¹
    let P := x-2
    η*δ (ax z T W L j)=
      -24*2*(P-2)*L+((-1+3*v+4*v^2)*(2-P)*T+(13-30*v)*(η*δ W)-
        (3*T-30*W+8*T*v)*v^2*(η*δ z))/2 ∧
    η*δ (ay z T W L j)=
      -48*2*(P-2)*L+(-3+v+4*v^2)*(2-P)*T+(13-30*v)*(η*δ W)-
        (T-30*W+8*T*v)*v^2*(η*δ z) := by
  simp only [ax,ay,div_eq_mul_inv,←inv_pow]
  simp only [Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,map_add,map_sub,map_neg,
    Fast.derivative_numeral δ 2,Fast.derivative_numeral δ 3,Fast.derivative_numeral δ 4,
    Fast.derivative_numeral δ 48,Fast.derivative_numeral δ 13,Fast.derivative_numeral δ 30,
    d.dj,sq,zero_mul,mul_zero,sub_zero,add_zero]
  constructor
  · linear_combination (-24)*d.dl + ((-1+3*z⁻¹+4*z⁻¹^2)/2)*d.dt
  · linear_combination (-48)*d.dl + (-3+z⁻¹+4*z⁻¹^2)*d.dt

theorem drates {M X : K} (nz : z≠0)
    (hM : eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)=η*M)
    (dd : η*δ (4*z^2*r)=(2-z)*(4*z^2*r+4*z)-4*(η*δ z)) :
    let v := z^2*r*X+M/4
    η*δ z = gz z r (x-η*X) + η*v ∧
    η*δ r = gr z r (x-η*X) + η*(-(1+2*z*r)*v*z⁻¹^2) := by
  dsimp only
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz δ (4:K),smul_eq_mul,smul_eq_mul,
    Fast.derivative_numeral δ 4,sq,Derivation.leibniz] at dd
  norm_num [smul_eq_mul] at dd
  unfold eqM2g at hM
  unfold gz gr
  constructor
  · linear_combination hM/4
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    have ii : z^2*z⁻¹^2=1 := by rw [←mul_pow,mul_inv_cancel₀ nz,one_pow]
    linear_combination dd/4 - (1+2*z*r)*hM/4 + η*(1+2*z*r)*(z^2*r*X+M/4)*ii
end
end QSR.Integration.Ord.AxisField.Lower.MixedAK
