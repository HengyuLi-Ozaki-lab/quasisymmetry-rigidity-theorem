import Scale69
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Rate73 (O : ValuationSubring K) (η : K) (n : ℕ) (x d : ResidueField O) :=
  ∃ z ∈ intrinsic h, Reduces O (η^n*z) x ∧ Reduces O (η^(n+1)*δ z) d

namespace Rate73
variable {h} {n j : ℕ} {x y d e : ResidueField O}

theorem add (a : Rate73 h O η n x d) (b : Rate73 h O η n y e) :
    Rate73 h O η n (x+y) (d+e) := by
  obtain ⟨p,mp,r,u⟩ := a
  obtain ⟨q,mq,s,v⟩ := b
  exact ⟨p+q,add_mem mp mq,by rw [mul_add];exact r.add s,by rw [map_add,mul_add];exact u.add v⟩

theorem sub (a : Rate73 h O η n x d) (b : Rate73 h O η n y e) :
    Rate73 h O η n (x-y) (d-e) := by
  obtain ⟨p,mp,r,u⟩ := a
  obtain ⟨q,mq,s,v⟩ := b
  exact ⟨p-q,sub_mem mp mq,by rw [mul_sub];exact r.sub s,by rw [map_sub,mul_sub];exact u.sub v⟩

theorem mul (a : Rate73 h O η n x d) (b : Rate73 h O η j y e) :
    Rate73 h O η (n+j) (x*y) (x*e+y*d) := by
  obtain ⟨p,mp,r,u⟩ := a
  obtain ⟨q,mq,s,v⟩ := b
  refine ⟨p*q,mul_mem mp mq,?_,?_⟩
  · rw [pow_add]
    convert r.mul s using 1
    ring
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,pow_add,pow_add]
  convert (r.mul v).add (s.mul u) using 1
  simp only [pow_add]
  ring

theorem mulN (q : ℕ) (a : Rate73 h O η n x d) :
    Rate73 h O η n ((q:ResidueField O)*x) (q*d) := by
  obtain ⟨p,mp,r,u⟩ := a
  have c : Reduces O (q:K) q := ⟨(q:O),map_natCast O.subtype _,map_natCast _ _⟩
  refine ⟨(q:K)*p,mul_mem (natCast_mem _ _) mp,?_,?_⟩
  · rw [mul_left_comm];exact c.mul r
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,δ.map_natCast,mul_zero,add_zero,mul_left_comm]
  exact c.mul u

theorem sq (a : Rate73 h O η n x d) : Rate73 h O η (n+n) (x^2) (2*x*d) := by
  convert a.mul a using 1 <;> ring

theorem cube (a : Rate73 h O η n x d) : Rate73 h O η (n+n+n) (x^3) (3*x^2*d) := by
  convert a.sq.mul a using 1 <;> ring

theorem fourth (a : Rate73 h O η n x d) : Rate73 h O η (n+n+n+n) (x^4) (4*x^3*d) := by
  convert a.cube.mul a using 1 <;> ring

theorem small (g : Tangent69 h O η) {z t : K} (m : z ∈ intrinsic h)
    (r : Reduces O (t*z) 0) : Reduces O (t*η*δ z) 0 := by
  by_cases b : z = 0
  · rw [b,map_zero,mul_zero];exact Reduces.zero O
  have s := r.mul (Reduces.self (⟨_,g.log _ m⟩ : O))
  dsimp only at s
  rwa [zero_mul,mul_assoc t z,mul_div_cancel₀ _ b,← mul_assoc] at s

theorem next (a : Rate73 h O η n x d) (g : Tangent69 h O η) {z : K}
    (m : z ∈ intrinsic h) (r : Reduces O (η^n*z) x) : Reduces O (η^(n+1)*δ z) d := by
  obtain ⟨p,mp,r',u⟩ := a
  have sub := r.sub r'
  rw [← mul_sub,sub_self] at sub
  have b := small g (sub_mem m mp) sub
  rw [← pow_succ,map_sub,mul_sub] at b
  have v := b.add u
  rwa [sub_add_cancel,zero_add] at v
end Rate73

end QSR.Integration.Ord.AxisField.Lower
