import Witness2z
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

def Span (O : ValuationSubring K) (a b z : K) : Prop :=
  ∃ c d : K, c ∈ O ∧ d ∈ O ∧ z=a*c+b*d

variable {a z x y l r : K}

theorem Span.left (h : z/a ∈ O) (na : a≠0) : Span O a l z :=
  ⟨z/a,0,h,O.zero_mem,by rw [mul_zero, add_zero,mul_div_cancel₀ _ na]⟩

theorem Span.pair (hx : x/r∈O) (hy : y/r∈O) (nr : r≠0) : Span O a (r^2) (x*y) := by
  refine ⟨0,x/r*(y/r),O.zero_mem,O.toSubring.mul_mem hx hy,?_⟩
  rw [mul_zero,zero_add,div_mul_div_comm,←sq,mul_div_cancel₀ _ (pow_ne_zero _ nr)]

theorem Span.plus (p : Span O a l x) (q : Span O a l y) : Span O a l (x+y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := p
  obtain ⟨w,z,hw,hz,rfl⟩ := q
  exact ⟨_,_,O.toSubring.add_mem hu hw,O.toSubring.add_mem hv hz,by ring⟩

theorem Span.minus (p : Span O a l x) (q : Span O a l y) : Span O a l (x-y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := p
  obtain ⟨w,z,hw,hz,rfl⟩ := q
  exact ⟨_,_,O.toSubring.sub_mem hu hw,O.toSubring.sub_mem hv hz,by ring⟩

theorem Span.mul (p : Span O a l x) (q : y∈O) : Span O a l (x*y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := p
  exact ⟨_,_,O.toSubring.mul_mem hu q,O.toSubring.mul_mem hv q,by ring⟩

theorem Span.kill (p : Span O a l (x*y)) {u : ResidueField O}
    (q : Reduces O x u) (n : u≠0) : Span O a l y := by
  have d := p.mul (as_member (q.inv n))
  rwa [mul_comm x y,mul_assoc,mul_inv_cancel₀ (q.nonzero n),mul_one] at d

theorem Span.der (p : Span O a l x) (g : Tangent69 h O η) (mx : x∈intrinsic h) :
    Span O a l (η*δ x) := by
  have v := g.jets _ mx 1
  rw [pow_one] at v
  by_cases zx : x=0
  · rw [zx,map_zero,mul_zero]
    exact ⟨0,0,O.zero_mem,O.zero_mem,by ring⟩
  have q := p.mul v
  rwa [mul_div_cancel₀ _ zx] at q

theorem Span.restrict (ha : a∈O) (hl : l∈O) (p : Span O a (r^2) x) (q : Span O a l r) :
    Span O a (l^2) x := by
  obtain ⟨c,d,mc,md,rfl⟩ := p
  obtain ⟨u,v,mu,mv,rfl⟩ := q
  have net : ∀ (h₁ : a ∈ O) (h₂ : l ∈ O), Span O a (l^2) (a*c+(a*u+l*v)^2*d) := by
    intro h₁ h₂
    let S := O.toSubring
    exact ⟨c+(a*u*u+l*u*v+l*u*v)*d,v*v*d,
      S.add_mem mc (S.mul_mem (S.add_mem (S.add_mem (S.mul_mem (S.mul_mem h₁ mu) mu)
        (S.mul_mem (S.mul_mem h₂ mu) mv)) (S.mul_mem (S.mul_mem h₂ mu) mv)) md),
      S.mul_mem (S.mul_mem mv mv) md,by ring⟩
  exact net ha hl

theorem reduce_scale {d r c b : K} {v : ResidueField O}
    (p : Span O a (r^2) (c*r+b*d)) (rc : Reduces O c v) (nv : v≠0)
    (sr : Reduces O r 0) (mb : b∈O) : Span O a d r := by
  obtain ⟨u,w,mu,mw,eq⟩ := p
  have q := rc.sub (smulW1f sr mw)
  rw [sub_zero] at q
  apply Span.kill (x:=c-r*w) _ q nv
  exact ⟨u,-b,mu,O.toSubring.neg_mem mb,by linear_combination eq⟩

end QSR.Integration.Ord.AxisField.Lower.ScaleI
