import Limit75
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F}
theorem face77 {k a η s p q r : F} {A b S P Q R : ResidueField O} (hk : k ≠ 0)
    (ha : Reduces O a A) (hb : Reduces O (η/k⁻¹^2) b)
    (hs : Reduces O s S) (hp : Reduces O (η*p) P)
    (hq : Reduces O (η^2*q) Q) (hr : Reduces O (η^3*r) R)
    (e : Reduces O (k⁻¹^4*η^2*(2*k^4*(s*q+p^2))) 0 ∧
      Reduces O (k⁻¹^4*η^3*(2*k^4*(s*r+3*p*q))) 0 ∧
      Reduces O (k⁻¹^2*η^4*(32*k^6*s^2*p^2+8*a^2*k^2*(p*r+q^2))) 0) :
    2*(S*Q+P^2) = 0 ∧ 2*(S*R+3*P*Q) = 0 ∧
      32*b^2*S^2*P^2+8*A^2*(P*R+Q^2) = 0 := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have u := (num 2).mul ((hs.mul hq).add (hp.pow 2))
  have v := (num 2).mul ((hs.mul hr).add (((num 3).mul hp).mul hq))
  have w := ((((num 32).mul (hb.pow 2)).mul (hs.pow 2)).mul (hp.pow 2)).add
    (((num 8).mul (ha.pow 2)).mul ((hp.mul hr).add (hq.pow 2)))
  simp only [Nat.cast_ofNat] at u v w
  obtain ⟨e₁,e₂,e₃⟩ := e
  have h₁ : k⁻¹^4*η^2*(2*k^4*(s*q+p^2)) = 2*(s*(η^2*q)+(η*p)^2) := by
    field_simp
    ring
  have h₂ : k⁻¹^4*η^3*(2*k^4*(s*r+3*p*q)) = 2*(s*(η^3*r)+3*(η*p)*(η^2*q)) := by
    field_simp
    ring
  have h₃ : k⁻¹^2*η^4*(32*k^6*s^2*p^2+8*a^2*k^2*(p*r+q^2)) =
      32*(η/k⁻¹^2)^2*s^2*(η*p)^2+8*a^2*((η*p)*(η^3*r)+(η^2*q)^2) := by
    rw [inv_pow,div_inv_eq_mul]
    field_simp
    ring
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  exact ⟨u.unique e₁,v.unique e₂,w.unique e₃⟩

end QSR.Integration.Ord.AxisField.Lower
