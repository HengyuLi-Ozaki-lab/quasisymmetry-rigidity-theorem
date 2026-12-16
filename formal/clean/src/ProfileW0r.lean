import JointCases156
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EndW0r

def profile (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  let z := m.b*r.p₂ 2 / m.a
  let ξ := 4*r.p₂ 0 - 2*z - m.b*m.lam
  r.p₂ 1 = 0 ∧ r.p₂ 0=(5*ξ-22)/12+m.b*m.lam/2 ∧ z=(ξ-11)/3+m.b*m.lam/2

private theorem imaginary {F : Type} [Field F] [CharZero F] (φ : ℝ →+* F)
    {w : F} {c b x y : ℝ} (hc : 0<c) (hb : b≠0) (head : 2*w^2 + φ c = 0)
    (f : φ (c*x) = φ (6*b*y) * w) : x=0 ∧ y=0 := by
  have z : 2*(c*x)^2+(6*b*y)^2*c=0 := by
    apply φ.injective
    rw [map_add,map_mul,map_ofNat,map_pow,f,mul_pow,map_mul φ ((6*b*y)^2) c,map_pow,map_zero]
    linear_combination (φ (6*b*y))^2*head
  have l : 0 ≤ 2*(c*x)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have t : 0 ≤ (6*b*y)^2*c := mul_nonneg (sq_nonneg _) hc.le
  have lx : c*x=0 := sq_eq_zero_iff.mp (by linarith only [l,t,z])
  have ly : (6*b*y)^2*c=0 := by linarith only [l,t,z]
  exact ⟨(mul_eq_zero.mp lx).resolve_left hc.ne',
    (mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ly).resolve_right hc.ne'))).resolve_left
      (mul_ne_zero (by norm_num) hb)⟩

theorem extract (r : Remaining) (co : ConstantsIn O) {w : ResidueField O}
    (head : 2*w^2+putConstant co ((m.a:ℂ)*(m.b:ℂ))=0)
    (eq : EquationN1r h r co w 0) : profile m r := by
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  let p := r.p₂ 0
  let q := r.p₂ 1
  let c := m.a*m.b
  let z := m.b*r.p₂ 2/m.a
  let l := m.b*m.lam
  let ξ := 4*p-2*z-l
  let d := 2*p-4*z+l-5-(12-ξ)/2
  have head' : 2*w^2 + φ c = 0 := by
    change 2*w^2 + putConstant co ((m.a*m.b:ℝ):ℂ) = 0
    rw [Complex.ofReal_mul]
    exact head
  have hq : quadN1r (φ m.a) (φ m.b) (φ m.lam) (φ p) (φ q) (φ (r.p₂ 2)) w 0=0 := eq
  have f : φ (c*d) = φ (6*m.b*q) * w := by
    dsimp only [d,ξ,z,l,c]
    simp only [map_sub,map_add,map_mul,map_div₀,map_ofNat]
    unfold quadN1r at hq
    dsimp only [c] at *
    rw [map_mul] at head'
    linear_combination hq -
      (12-(4*φ p-2*(φ m.b*φ (r.p₂ 2)/φ m.a)-φ m.b*φ m.lam))/2 * head'
  obtain ⟨ex,ey⟩ := imaginary φ m.laws.elliptic
    (right_ne_zero_of_mul m.laws.elliptic.ne') head' f
  change q=0 ∧ p=(5*ξ-22)/12+l/2 ∧ z=(ξ-11)/3+l/2
  refine ⟨ey,?_,?_⟩ <;> dsimp only [d,ξ] at ex ⊢ <;> linarith only [ex]


end EndW0r
end QSR.Integration.Ord.AxisField.Lower
