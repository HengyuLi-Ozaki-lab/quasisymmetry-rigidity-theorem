import Assembly49

/-! Simultaneous value and two derivatives before specialization.
At first derivative order only the hidden weight one uses the jerk scale.
At second derivative order both weights use it, with one extra scale ξ. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable {O : ValuationSubring K}

def Double (h : Ready u m) (s : Scale O) (ξ : O) (n l : ℕ) (f : m.interval → ℝ)
    (v d a : ResidueField O) : Prop :=
  ∃ x : K, (realBridge h).rel f x ∧
    Reduces O (s.ε^n*(s.e:K)^l*x) v ∧
    Reduces O (s.ε^(n+1)*(s.e:K)^(l+1)*(s.w:K)^l*δ x) d ∧
    Reduces O (s.ε^(n+2)*(s.e:K)^(l+2)*(s.w:K)*(ξ:K)*δ (δ x)) a

namespace Double
variable {h : Ready u m} {s : Scale O} {ξ : O} {n l i j : ℕ}
  {f g : m.interval → ℝ} {v d a b t c : ResidueField O}

theorem const (h : Ready u m) (s : Scale O) (ξ : O) (lo : ConstantsIn O) (x : ℝ) :
    Double h s ξ 0 0 (fun _ => x) (putConstant lo (x:ℂ)) 0 0 := by
  refine ⟨algebraMap ℂ K (x:ℂ),(realBridge h).base x,?_,?_,?_⟩
  · simpa only [pow_zero,one_mul] using lo.specialize (x:ℂ)
  all_goals simp only [δ.map_algebraMap,map_zero,mul_zero]; exact Reduces.zero _

theorem adjust {v' d' a' : ResidueField O}
    (p : Double h s ξ n l f v d a) (x : v=v') (y : d=d') (z : a=a') :
    Double h s ξ n l f v' d' a' := x ▸ y ▸ z ▸ p

theorem add (p : Double h s ξ n l f v d a) (q : Double h s ξ n l g b t c) :
    Double h s ξ n l (fun r => f r+g r) (v+b) (d+t) (a+c) := by
  obtain ⟨x,px,p₀,p₁,p₂⟩ := p
  obtain ⟨y,py,q₀,q₁,q₂⟩ := q
  refine ⟨_,(realBridge h).add px py,?_,?_,?_⟩
  all_goals simp only [map_add,mul_add]
  · exact p₀.add q₀
  · exact p₁.add q₁
  · exact p₂.add q₂

theorem sub (p : Double h s ξ n l f v d a) (q : Double h s ξ n l g b t c) :
    Double h s ξ n l (fun r => f r-g r) (v-b) (d-t) (a-c) := by
  obtain ⟨x,px,p₀,p₁,p₂⟩ := p
  obtain ⟨y,py,q₀,q₁,q₂⟩ := q
  refine ⟨_,(realBridge h).sub px py,?_,?_,?_⟩
  all_goals simp only [map_sub,mul_sub]
  · exact p₀.sub q₀
  · exact p₁.sub q₁
  · exact p₂.sub q₂

theorem neg (p : Double h s ξ n l f v d a) :
    Double h s ξ n l (fun r => -f r) (-v) (-d) (-a) := by
  obtain ⟨x,px,p₀,p₁,p₂⟩ := p
  refine ⟨_,(realBridge h).neg px,?_,?_,?_⟩
  all_goals simp only [map_neg,mul_neg]
  · exact p₀.neg
  · exact p₁.neg
  · exact p₂.neg

theorem raise (p : Double h s ξ n l f v d a) (i j : ℕ) :
    Double h s ξ (n+i) (l+j) f (0^i * residue O s.e ^ j * v)
      (0^i * residue O s.e ^ j * residue O s.w ^ j * d) (0^i * residue O s.e ^ j * a) := by
  obtain ⟨x,px,p₀,p₁,p₂⟩ := p
  have z := (s.small.pow i).mul ((Reduces.self s.e).pow j)
  refine ⟨_,px,?_,?_,?_⟩
  · convert z.mul p₀ using 1
    simp only [pow_add]
    ring
  · convert (z.mul ((Reduces.self s.w).pow j)).mul p₁ using 1
    simp only [pow_add]
    ring
  · convert z.mul p₂ using 1
    simp only [pow_add]
    ring

theorem mul (p : Double h s ξ n l f v d a) (q : Double h s ξ i j g b t c)
    (hj : l+j ≤ 1) :
    Double h s ξ (n+i) (l+j) (fun r => f r*g r) (v*b)
      (residue O s.w^j*d*b+residue O s.w^l*v*t)
      (a*b+v*c+2*residue O ξ*residue O s.w^(1-(l+j))*d*t) := by
  obtain ⟨x,px,p₀,p₁,p₂⟩ := p
  obtain ⟨y,py,q₀,q₁,q₂⟩ := q
  have w := Reduces.self s.w
  refine ⟨_,(realBridge h).mul px py,?_,?_,?_⟩
  · convert p₀.mul q₀ using 1
    simp only [pow_add]
    ring
  · convert (((w.pow j).mul p₁).mul q₀).add (((w.pow l).mul p₀).mul q₁) using 1
    simp only [Derivation.leibniz,smul_eq_mul,pow_add]
    ring
  · have two : Reduces O 2 2 := by simpa only [one_add_one_eq_two] using ((Reduces.one O).add (Reduces.one O))
    have cross := ((((two.mul (Reduces.self ξ)).mul (w.pow (1-(l+j)))).mul p₁).mul q₁)
    convert ((p₂.mul q₀).add (p₀.mul q₂)).add cross using 1
    have comb : (s.w:K)^(1-(l+j)) * (s.w:K)^l * (s.w:K)^j = (s.w:K) := by
      rw [mul_assoc,← pow_add,← pow_add,Nat.sub_add_cancel hj,pow_one]
    simp only [Derivation.leibniz,map_add,smul_eq_mul,pow_add]
    linear_combination -2*s.ε^n*s.ε^i*s.ε^2*(s.e:K)^l*(s.e:K)^j*(s.e:K)^2*
      (ξ:K)*δ x*δ y*comb
end Double

end QSR.Integration.Ord.AxisField.Fast
