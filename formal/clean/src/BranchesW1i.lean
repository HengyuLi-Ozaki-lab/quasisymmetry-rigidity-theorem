import FaceW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {R : ResidueField O}

def RatiosW1i (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
  let a := putConstant co (m.a:ℂ)
  (X h/k h ∈ O → ∃ d z, Reduces O (X h/k h) d ∧ Reduces O (V76 h/k h) z ∧
    z^2+a^2+4*a^2*d^2=0 ∧ (z=0 ↔ d^2 = -(1/4))) ∧
  (X h/k h ∉ O → ∃ z, Reduces O (V76 h/X h) z ∧ z≠0 ∧ z^2+4*a^2=0)

theorem ratiosW1i (r : Remaining) (rows : FieldRows h r) (g : MovingW1i h O η R)
    (co : ConstantsIn O) : RatiosW1i h O co := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nr := nonzeroIW1i g.pos
  constructor
  · intro xk
    have mγ := inv_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1)
    have hb : Reduces O ((k h)⁻¹*k h) 1 := by rw [inv_mul_cancel₀ nk];exact Reduces.one O
    have dg : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
      have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
        rw [Derivation.leibniz_inv,smul_eq_mul,X]
        field_simp
        ring
      rw [q,g.one]
      exact (Reduces.one O).neg
    rw [div_eq_inv_mul] at xk
    obtain ⟨d,md⟩ : ∃ d, Reduces O ((k h)⁻¹*X h) d := ⟨_, Reduces.self (⟨_,xk⟩:O)⟩
    have iz := boundW1i r rows g (inv_ne_zero nk) (as_member hb) xk
    obtain ⟨z,hz⟩ : ∃ z, Reduces O ((k h)⁻¹*V76 h) z := ⟨_,Reduces.self (⟨_,iz⟩:O)⟩
    obtain ⟨e,f⟩ := faceW1i r rows g co mγ (inv_ne_zero nk) dg hz hb md
    have eq : z^2+a^2+4*a^2*d^2=0 := by
      apply mul_left_cancel₀ nr
      rw [mul_zero]
      linear_combination f+12*a^2*d*R*e
    refine ⟨d,z,by rwa [div_eq_inv_mul],by rwa [div_eq_inv_mul],eq,?_⟩
    constructor
    · intro z0
      rw [z0] at eq
      apply mul_left_cancel₀ (pow_ne_zero 2 na)
      linear_combination eq/4
    · intro de
      apply sq_eq_zero_iff.mp
      linear_combination eq-4*a^2*de
  · intro bad
    obtain ⟨c,one,_,s⟩:=pole_inverse bad
    have qi := eq_inv_of_mul_eq_one_left g.one
    have sm : Reduces O (η*k h) 0 := by
      refine ⟨c,?_,s⟩
      rw [qi,←div_eq_inv_mul,←inv_div]
      exact eq_inv_of_mul_eq_one_left one
    have dg : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
    have pr := positiveW1i g g.me g.ne dg sm
    have hn := mul_ne_zero nr (polarIW1i pr)
    have md : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
    have iz := boundW1i r rows g g.ne (as_member sm) (as_member md)
    obtain ⟨z,hz⟩ : ∃ z, Reduces O (η*V76 h) z := ⟨_,Reduces.self (⟨_,iz⟩:O)⟩
    have f := (faceW1i r rows g co g.me g.ne dg hz sm md).2
    have eq : z^2+4*a^2=0 := by
      apply mul_left_cancel₀ hn
      rw [mul_zero]
      linear_combination f
    refine ⟨z,by rwa [div_eq_inv_mul,←qi],?_,eq⟩
    intro hz0
    rw [hz0,zero_pow (by decide : 2≠0),zero_add] at eq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 na) eq

end QSR.Integration.Ord.AxisField.Lower
