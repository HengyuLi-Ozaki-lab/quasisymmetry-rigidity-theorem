import ExcludeAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


structure Quad (O : ValuationSubring K) (η ρ x x₀ x₁ x₂ x₃ : K)
    (a b p q n : ResidueField O) : Prop where
  actual : Reduces O x a
  c0 : Lin O (ρ*η) x₀ x₂ a p
  c1 : Lin O (ρ*η) x₁ x₃ b q
  adj : Reduces O (ρ*(x-x₀-η*x₁)) n

variable {x x₀ x₁ x₂ x₃ y y₀ y₁ y₂ y₃ : K} {a b p q n c d r s m₀ E : ResidueField O}

theorem Quad.still (η ρ : K) (z : Reduces O x a) :
    Quad O η ρ x x 0 x 0 a 0 0 0 0 :=
  ⟨z,fixed _ z,fixed _ (Reduces.zero O),by rw [sub_self,mul_zero,sub_zero,mul_zero];exact Reduces.zero O⟩

theorem Quad.leading (l : Lin O (ρ*η) x x₀ a p) :
    Quad O η ρ x x 0 x₀ 0 a 0 p 0 0 :=
  ⟨l.actual,l,fixed _ (Reduces.zero O),by rw [sub_self,mul_zero,sub_zero,mul_zero];exact Reduces.zero O⟩

theorem Quad.qnum (O : ValuationSubring K) (η ρ : K) (i : ℕ) :
    Quad O η ρ (i:K) (i:K) 0 (i:K) 0 (i:ResidueField O) 0 0 0 0 :=
  Quad.still η ρ (num O ρ i).actual

theorem Quad.add (l : Quad O η ρ x x₀ x₁ x₂ x₃ a b p q n)
    (k : Quad O η ρ y y₀ y₁ y₂ y₃ c d r s m₀) :
    Quad O η ρ (x+y) (x₀+y₀) (x₁+y₁) (x₂+y₂) (x₃+y₃)
      (a+c) (b+d) (p+r) (q+s) (n+m₀) := by
  refine ⟨l.actual.add k.actual,l.c0.add k.c0,l.c1.add k.c1,?_⟩
  convert l.adj.add k.adj using 1
  ring

theorem Quad.neg (l : Quad O η ρ x x₀ x₁ x₂ x₃ a b p q n) :
    Quad O η ρ (-x) (-x₀) (-x₁) (-x₂) (-x₃) (-a) (-b) (-p) (-q) (-n) := by
  refine ⟨l.actual.neg,l.c0.neg,l.c1.neg,?_⟩
  convert l.adj.neg using 1
  ring

theorem Quad.mul (l : Quad O η ρ x x₀ x₁ x₂ x₃ a b p q n) (ee : Reduces O (ρ*η^2) E)
    (re : Reduces O η 0) (k : Quad O η ρ y y₀ y₁ y₂ y₃ c d r s m₀) :
    Quad O η ρ (x*y) (x₀*y₀) (x₁*y₀+x₀*y₁) (x₂*y₂) (x₃*y₂+x₂*y₃)
      (a*c) (b*c+a*d) (a*r+c*p) (b*r+c*q+(a*s+d*p)) (n*c+a*m₀+E*(b*d)) := by
  refine ⟨l.actual.mul k.actual,l.c0.mul k.c0,(l.c1.mul k.c0).add (l.c0.mul k.c1),?_⟩
  convert ((l.adj.mul k.actual).add ((l.c0.actual.add (re.mul l.c1.actual)).mul k.adj)).add
    (ee.mul (l.c1.actual.mul k.c1.actual)) using 1 <;> ring

theorem Quad.close (l : Quad O η ρ x x₀ x₁ x₂ x₃ a b p q n)
    {R S z z₀ : K} {rS rR v w : ResidueField O}
    (ss : Reduces O S rS) (rr : Reduces O (ρ*(R-η*S)) rR)
    (lz : Lin O (ρ*η) z z₀ v w) (f0 : x₀=R*z) (f1 : x₃+S*z₀=0) :
    Reduces O (ρ*x) (n+q+rS*w+rR*v) := by
  convert ((l.adj.add l.c1.step).add (ss.mul lz.step)).add (rr.mul lz.actual) using 1
  linear_combination ρ*f0 + ρ*η*f1

theorem Quad.kill (l : Quad O η ρ x x₀ x₁ x₂ x₃ a b p q n)
    (ee : Reduces O (ρ*η^2) E) (ne : η≠0)
    {R S z z₀ : K} {rS rR v w : ResidueField O}
    (ss : Reduces O S rS) (rr : Reduces O (ρ*(R-η*S)) rR)
    (lz : Lin O (ρ*η) z z₀ v w) (f0 : x₀=R*z) (f1 : x₃+S*z₀=0)
    (tiny : Tiny134 O (η^2) x) : n+q+rS*w+rR*v=0 := by
  have v := ee.mul tiny
  rw [mul_zero,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 ne)] at v
  exact (l.close ss rr lz f0 f1).unique v

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
