import Double50
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

namespace Double
variable {O : ValuationSubring K} {h : Ready u m} {s : Scale O} {ξ : O} {n l : ℕ}
  {f g : m.interval → ℝ} {v d a : ResidueField O}

theorem inv (p : Double h s ξ 0 0 f v d a) (nz : ∀ r, f r ≠ 0) (hv : v ≠ 0) :
    Double h s ξ 0 0 (fun r => (f r)⁻¹) v⁻¹ (-(v⁻¹)^2*d)
      (2*residue O ξ * residue O s.w * (v⁻¹)^3 * d^2 - (v⁻¹)^2*a) := by
  obtain ⟨x,px,p₀,p₁,p₂⟩ := p
  have ih := (realBridge h).div ((realBridge h).base 1) px nz
  simp only [map_one,one_div] at ih
  refine ⟨_,ih,?_,?_,?_⟩
  all_goals simp only [pow_zero,one_mul,mul_one] at p₀ p₁ ⊢
  · exact p₀.inv hv
  · convert ((p₀.inv hv).pow 2).neg.mul p₁ using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  · have two : Reduces O 2 2 := by simpa only [one_add_one_eq_two] using ((Reduces.one O).add (Reduces.one O))
    have one := p₀.inv hv
    have q := ((((two.mul (Reduces.self ξ)).mul (Reduces.self s.w)).mul (one.pow 3)).mul (p₁.pow 2))
    convert q.sub ((one.pow 2).mul p₂) using 1
    simp only [Derivation.leibniz_inv,smul_eq_mul,pow_two,Derivation.leibniz,map_neg]
    ring

theorem as_div (p : Double h s ξ n l (fun r => f r * (g r)⁻¹) v d a) :
    Double h s ξ n l (fun r => f r / g r) v d a := by
  simp only [div_eq_mul_inv]
  exact p

theorem as_pow (i : ℕ) (p : Double h s ξ n l (fun r => f r ^ i * f r) v d a) :
    Double h s ξ n l (fun r => f r ^ (i+1)) v d a := by
  simp only [pow_succ]
  exact p

theorem as_square (p : Double h s ξ n l (fun r => f r * f r) v d a) :
    Double h s ξ n l (fun r => f r ^ 2) v d a := by
  simp only [pow_two]
  exact p

theorem derivative_zero {r : Remaining} (rows : FieldRows h r)
    {b t c : ResidueField O}
    (p : Double h s ξ 3 1 (fun u => Lead.total (Lead.par m r) (low m u.val)) v d a)
    (q : Double h s ξ 4 1 (fun u => Lead.remainder (Lead.par m r) (low m u.val)) b t c) :
    residue O ξ * residue O s.e * t + a = 0 := by
  obtain ⟨x,tx,_,_,dx⟩ := p
  obtain ⟨y,ty,_,yy,_⟩ := q
  have e := congrArg δ (physical_rate h r rows tx ty)
  rw [map_add,map_zero] at e
  have pp := (((Reduces.self ξ).mul (Reduces.self s.e)).mul yy).add dx
  refine pp.unique ?_
  rw [show (ξ:K)*(s.e:K)*(s.ε^(4+1)*(s.e:K)^(1+1)*(s.w:K)^1*δ y)+
    s.ε^(3+2)*(s.e:K)^(1+2)*(s.w:K)*(ξ:K)*δ (δ x) =
    s.ε^5*(s.e:K)^3*(s.w:K)*(ξ:K)*(δ y+δ (δ x)) by ring,e,mul_zero]
  exact Reduces.zero O
end Double

end QSR.Integration.Ord.AxisField.Fast
