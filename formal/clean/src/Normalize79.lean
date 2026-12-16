import Assembly77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] [CharZero F]
variable {a b s p q d f : F}

theorem clear79 (nb : b ≠ 0) (no : 4*a^2+b^2*s^2 ≠ 0)
    (p0 : 2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0)
    (gram : 4*(4*a^2*d+b^2*s*p)*(4*a^2*d*f+b^2*p*q)=(2*a*b*(s*f-q))^2) :
    let x := 2*a/b
    x^2+s^2 ≠ 0 ∧ x*(x*f)+s*q+(x*d)^2+p^2=0 ∧
      4*(x*(x*d)+s*p)*((x*d)*(x*f)+p*q)=(s*(x*f)-x*q)^2 := by
  intro x
  have a0 : b^2*x^2=4*a^2 := by unfold x;field_simp;ring
  have b0 := pow_ne_zero 2 nb
  refine ⟨fun e => no ?_,?_,?_⟩
  · linear_combination b^2*e - a0
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F) ≠ 0) b0)
    linear_combination p0 + 2*(f+d^2)*a0
  · have h1 : b^2*(x*(x*d)+s*p)=4*a^2*d+b^2*s*p := by linear_combination d*a0
    have h2 : b^2*((x*d)*(x*f)+p*q)=4*a^2*d*f+b^2*p*q := by linear_combination d*f*a0
    have h3 : b^2*(s*(x*f)-x*q)=2*a*b*(s*f-q) := by unfold x;field_simp;ring
    rw [← h1,← h2,← h3] at gram
    apply mul_left_cancel₀ (pow_ne_zero 4 nb)
    linear_combination gram

theorem classify79 {t z : F} (no : 4*a^2+b^2*s^2 ≠ 0)
    (p0 : 2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0)
    (p1 : 2*b^2*(s*t+3*p*q)+8*a^2*(z+3*d*f)=0)
    (p2 : -2*(-t-d*q+f*p+z*s)=0)
    (gram : 4*(4*a^2*d+b^2*s*p)*(4*a^2*d*f+b^2*p*q)=(2*a*b*(s*f-q))^2)
    (e : s*f=q) :
    z=d*f ∧ t=p*f ∧ (f=0 ∨ 4*a^2*d+b^2*s*p=0) ∧ (f=0 → 4*a^2*d^2+b^2*p^2=0) := by
  subst q
  let L := 4*a^2*d+b^2*s*p
  have v : 4*f*L^2=0 := by
    unfold L
    linear_combination gram
  have alt : f=0 ∨ L=0 := by
    rcases mul_eq_zero.mp v with h|h
    · exact .inl ((mul_eq_zero.mp h).resolve_left (by norm_num))
    · exact .inr (pow_eq_zero h)
  have lf : L*f=0 := by rcases alt with h|h <;> simp [h]
  unfold L at lf
  have zz : z=d*f := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F) ≠ 0) no)
    linear_combination p1-b^2*s*p2-8*lf
  refine ⟨zz,?_,alt,?_⟩
  · rw [zz] at p2
    linear_combination p2 / 2
  intro f0
  rw [f0] at p0
  linear_combination p0 / 2

end QSR.Integration.Ord.AxisField.Lower
