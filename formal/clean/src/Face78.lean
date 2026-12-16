import Cost78
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F}
theorem face78 {k a ε η s p q r x d f z : F}
    {A b S P Q R D T Z : ResidueField O} (hk : k ≠ 0)
    (ha : Reduces O a A) (hb : Reduces O (ε/k⁻¹^2) b)
    (hs : Reduces O s S) (hp : Reduces O (η*p) P)
    (hq : Reduces O (η^2*q) Q) (hr : Reduces O (η^3*r) R)
    (hx : ε*x=1) (hd : Reduces O (ε*η*d) D)
    (hf : Reduces O (ε*η^2*f) T) (hz : Reduces O (ε*η^3*z) Z)
    (e :
    Reduces O (ε^2*η^2*(2*k^4*(s*q+p^2)+8*a^2*(x*f+d^2))) 0 ∧
    Reduces O (ε^2*η^3*(2*k^4*(s*r+3*p*q)+8*a^2*(x*z+3*d*f))) 0 ∧
    Reduces O (k⁻¹^2*ε*η^3*(-2*k^2*(-(x*r)-d*q+f*p+z*s))) 0 ∧
    Reduces O (ε^2*η^4*(2*k^4*(p*r+q^2)+8*a^2*(d*z+f^2))) 0) :
    2*b^2*(S*Q+P^2)+8*A^2*(T+D^2)=0 ∧
    2*b^2*(S*R+3*P*Q)+8*A^2*(Z+3*D*T)=0 ∧
    -2*(-R-D*Q+T*P+Z*S)=0 ∧
    2*b^2*(P*R+Q^2)+8*A^2*(D*Z+T^2)=0 := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  rw [inv_pow,div_inv_eq_mul] at hb
  have c := (num 2).mul (hb.pow 2)
  have b' := (num 8).mul (ha.pow 2)
  have rx : Reduces O (ε*x) 1 := by rw [hx];exact Reduces.one O
  have u := (c.mul ((hs.mul hq).add (hp.pow 2))).add (b'.mul ((rx.mul hf).add (hd.pow 2)))
  have v := (c.mul ((hs.mul hr).add (((num 3).mul hp).mul hq))).add
    (b'.mul ((rx.mul hz).add (((num 3).mul hd).mul hf)))
  have w := (num 2).neg.mul (((((rx.mul hr).neg).sub (hd.mul hq)).add (hf.mul hp)).add (hz.mul hs))
  have l := (c.mul ((hp.mul hr).add (hq.pow 2))).add (b'.mul ((hd.mul hz).add (hf.pow 2)))
  simp only [Nat.cast_ofNat,one_mul] at u v w l
  obtain ⟨e₁,e₂,e₃,e₄⟩ := e
  refine ⟨u.unique ?_,v.unique ?_,w.unique ?_,l.unique ?_⟩
  · convert e₁ using 1
    ring
  · convert e₂ using 1
    ring
  · convert e₃ using 1
    field_simp
    ring
  · convert e₄ using 1
    ring

end QSR.Integration.Ord.AxisField.Lower
