import Filtration0w

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}

theorem linear (d : Time0u.Base h O co w) (rx : Reduces O (X h) x)
    {z A B : K} {a b : ResidueField O}
    (mz : z∈intrinsic h) (eq : δ z=A*z+B) (ra : Reduces O A a) (rb : Reduces O B b)
    (nd : ∀ i : ℚ, 0 < i → a≠(i:ResidueField O)*x) :
    ∃ v, Reduces O z v ∧ a*v+b=0 := by
  have inside : z∈O := by
    by_contra bad
    have nz : z≠0 := by intro e;rw [e] at bad;exact bad O.zero_mem
    obtain ⟨s,one,_,small⟩ := pole_inverse bad
    have inv : Reduces O z⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
    have fr := (ra.add (rb.mul inv)).neg
    rw [mul_zero,add_zero] at fr
    have law : δ (z⁻¹) / z⁻¹= -(A+B*z⁻¹) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,eq]
      field_simp
      ring
    rw [←law] at fr
    obtain ⟨i,pi,e⟩ := d.strict (inv_mem mz) (inv_ne_zero nz) inv fr rx
    apply nd i pi
    rw [neg_mul] at e
    exact neg_injective e
  have r := Reduces.self (⟨z,inside⟩:O)
  have sp := d.still _ mz inside
  rw [eq] at sp
  exact ⟨_,r,((ra.mul r).add rb).unique sp⟩

theorem noRatio {F : Type} [Field F] [CharZero F] {w x : F}
    (nw : w≠0) (v : x=w ∨ 2*x=w ∨ 16*x=7*w ∨ 3*x=2*w) (i : ℚ) (hi : 0 < i) :
    x-2*w ≠ (i:F)*x := by
  intro eq
  rcases v with h|h|h|h
  · have nn : (i:F)+1≠0 := by exact_mod_cast (show i+1≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -eq+(1-(i:F))*h
  · have nn : (i:F)+3≠0 := by exact_mod_cast (show i+3≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -2*eq+(1-(i:F))*h
  · have nn : 7*(i:F)+25≠0 := by exact_mod_cast (show 7*i+25≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -16*eq+(1-(i:F))*h
  · have nn : 2*(i:F)+4≠0 := by exact_mod_cast (show 2*i+4≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -3*eq+(1-(i:F))*h

theorem noDouble {F : Type} [Field F] [CharZero F] {w x : F}
    (nw : w≠0) (v : x=w ∨ 2*x=w) (i : ℚ) (hi : 0 < i) :
    2*x-2*w ≠ (i:F)*x := by
  intro eq
  rcases v with h|h
  · have nn : (i:F)≠0 := Rat.cast_ne_zero.mpr hi.ne'
    apply mul_ne_zero nn nw
    linear_combination -eq+(2-(i:F))*h
  · have nn : (i:F)+2≠0 := by exact_mod_cast (show i+2≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -2*eq+(2-(i:F))*h

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
