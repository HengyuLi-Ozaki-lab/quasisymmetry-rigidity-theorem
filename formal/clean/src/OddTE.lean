import ParityTE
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
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r
variable {w x t : ℂ} {r : Remaining}


open Equal0v SmallAB

theorem oddParity (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    {w t : ResidueField O} (ρ E : ℝ)
    (sq : w^2= -putConstant co ((m.a*m.b:ℝ):ℂ))
    (te : t^2=putConstant co (E:ℂ))
    (q : r.p₂ 1=0)
    (eq : let x := putConstant co (ρ:ℂ)*w
          higher0v m r co w x 0 t (t*x) (t*x^2)=0) : Label0z.D m r=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  let B := m.a*(r.f₃ 1-3*r.m₂ 1)-m.b*r.f₃ 3
  have val : φ (remainder m r ρ E)=φ (288*m.a*m.b*B)*w := by
    dsimp only [higher0v] at eq
    have hc : co1 m r=0 := by rw [co1,pol1,q,Complex.ofReal_zero,mul_zero]
    rw [hc,map_zero,residual_eq,q,Complex.ofReal_zero,map_zero,response_eq,sq,te] at eq
    change putConstant co ((remainder m r ρ E:ℝ):ℂ) =
      putConstant co ((288*m.a*m.b*B:ℝ):ℂ)*w
    dsimp only [remainder, B]
    simp only [co0,co2,co3,co4,co5,co6,pol0,pol2,pol3,pol4,pol5,pol6,q,
      response,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg,
      Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_zero,map_add,map_sub,map_mul,
      map_neg,map_zero,map_pow,map_ofNat] at eq ⊢
    linear_combination eq
  have label : 288*m.a*m.b*B=0 := parity φ m.laws.elliptic sq val
  have b0 : B=0 := (mul_eq_zero.mp label).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) m.a_ne) (right_ne_zero_of_mul m.laws.elliptic.ne'))
  unfold Label0z.D
  have na := m.a_ne
  unfold B at b0
  field_simp
  linear_combination b0

theorem conclude {co : ConstantsIn O} {v x t : ResidueField O}
    (s : Stationary h r O co v x t) (ρ E : ℝ)
    (hx : x=putConstant co (ρ:ℂ)*v)
    (ht : t^2=putConstant co (E:ℂ)) :
    r.p₂ 1=0 ∧ Label0z.D m r=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sq : v^2= -putConstant co ((m.a*m.b:ℝ):ℂ) := by
    rw [Complex.ofReal_mul]
    exact s.base.sq
  subst x
  have ev := s.even
  dsimp only at ev
  rw [ht] at ev
  have p := evenParity ((putConstant co).comp Complex.ofRealHom) m r ρ E sq ev
  exact ⟨p, oddParity m r co ρ E sq ht p s.extra⟩

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
