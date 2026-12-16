import FoundW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

noncomputable def realCoefficientW0l (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  (4*m.a^2*r.p₂ 0 + 4*m.a^2 - m.a*(m.a*m.b)*m.lam - 2*(m.a*m.b)*r.p₂ 2) / m.a^2

noncomputable def parameterW0l (q : ℚ) : ℚ :=
  -(5*q^2+100*q+56)/(8*q^2-2*q-4)

theorem denominatorW0l {q : ℚ} (gt : 1<q) : 0<8*q^2-2*q-4 := by
  nlinarith [sq_nonneg (q-1)]

theorem rangeW0l {q : ℚ} (gt : 1<q) :
    -(161/2 : ℚ)<parameterW0l q ∧ parameterW0l q< -(5/8 : ℚ) := by
  unfold parameterW0l
  have d := denominatorW0l gt
  rw [lt_div_iff₀ d,div_lt_iff₀ d]
  constructor
  · nlinarith [sq_nonneg (q-1)]
  · linarith

theorem injectiveW0l {q s : ℚ} (gt : 1<q) (gs : 1<s)
    (h : parameterW0l q = parameterW0l s) : q=s := by
  have k : 0 < 45*q*s+26*q+26*s+16 := by
    have : 0<q := by linarith
    have : 0<s := by linarith
    positivity
  unfold parameterW0l at h
  rw [div_eq_div_iff (denominatorW0l gt).ne' (denominatorW0l gs).ne'] at h
  apply mul_right_cancel₀ k.ne'
  linear_combination h/18

theorem actualW0l (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    {q : ℚ} (gt : 1<q)
    (h0 : (8*(q:ResidueField O)^2-2*q-4)*putConstant co (coefficientW0l m r)+
      (5*(q:ResidueField O)^2+100*q+56)*(putConstant co (m.a:ℂ))^2=0) :
    realCoefficientW0l m r = (parameterW0l q:ℝ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have op : (8*(q:ℂ)^2-2*q-4)*coefficientW0l m r + (5*(q:ℂ)^2+100*q+56)*(m.a:ℂ)^2=0 := by
    apply (putConstant co).injective
    simp only [map_add,map_zero,map_mul,map_pow,map_ofNat,map_sub,map_ratCast]
    exact h0
  have den := (denominatorW0l gt).ne'
  have eq : (8*(q:ℂ)^2-2*q-4)≠0 := by exact_mod_cast den
  have na : (m.a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr m.a_ne
  apply Complex.ofReal_injective
  unfold realCoefficientW0l parameterW0l
  push_cast
  rw [div_eq_div_iff (pow_ne_zero 2 na) eq]
  dsimp only [coefficientW0l] at op
  linear_combination op

end QSR.Integration.Ord.AxisField.Lower
