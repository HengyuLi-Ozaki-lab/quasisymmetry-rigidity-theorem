import Pair74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {M : K} {x s w a c z v : ResidueField O}

theorem negPair74 {h : Ready u m} {t e : ResidueField O} (a : Pair74 h O η M t e) : Pair74 h O η M (-t) (-e) := by
  obtain ⟨p,mp,r,t⟩ := a
  exact ⟨-p,neg_mem mp,by rw [mul_neg];exact r.neg,by rw [map_neg,mul_neg];exact t.neg⟩

theorem erase74 (g : Tangent69 h O η) {A B C D : ResidueField O}
    (nx : x ≠ 0) (p : Pair74 h O η M A (-4*x*A))
    (q : Pair74 h O η M B (-6*x*B))
    (b : Pair74 h O η M C (6*x*C))
    (d : Pair74 h O η M D (12*x*D))
    (eq : A-B+C+D=0) : 160*A-216*B=0 := by
  have neg {y e : ResidueField O} (a : Pair74 h O η M y e) : Pair74 h O η M (-y) (-e) := by
    obtain ⟨p,mp,r,t⟩ := a
    exact ⟨-p,neg_mem mp,by rw [mul_neg];exact r.neg,by rw [map_neg,mul_neg];exact t.neg⟩
  have z1 := (((p.add (neg q)).add b).add d).zero g (by rw [← sub_eq_add_neg];exact eq)
  have r : 10*A-12*B-6*D=0 := by
    apply mul_right_injective₀ nx
    linear_combination 6*x*eq-z1
  have z2 := (((p.num 10).add (neg (q.num 12))).add (neg (d.num 6))).zero g (by
    simpa only [sub_eq_add_neg,Nat.cast_ofNat] using r)
  simp only [Nat.cast_ofNat] at z2
  apply mul_right_injective₀ nx
  linear_combination 12*x*r-z2

theorem drift74 [CharZero (ResidueField O)] {u : ResidueField O} (g : Tangent69 h O η) {P Q : ResidueField O}
    (nx : x ≠ 0) (s1 : Pair74 h O η 1 s (-2*x*s))
    (w1 : Pair74 h O η 1 w 0) (c1 : Pair74 h O η 1 c 0)
    (u1 : Pair74 h O η M u 0)
    (zt : Pair74 h O η M z (-(u*s*w*x)/2))
    (p : Pair74 h O η M P (6*x*P)) (q : Pair74 h O η M Q (12*x*Q))
    (eq : u*s^2*(-c-5*w^2+5*s)+13*s*w*z+48*P+3840*Q=0) :
    u*s^2*(4*c+7*w^2-40*s)+768*P+107520*Q=0 ∧ u*s^2*(160*(4*c+7*w^2)-8640*s)=0 := by
  have fix : Pair74 h O η 1 (c+5*w^2) 0 := by
    convert c1.add ((w1.fixed w1).num 5) using 1 <;> ring
  have a0 := (s1.times s1).times u1
  have ra := fix.times a0
  have rb := s1.times a0
  have rz := (s1.times w1).times zt
  have con := ((ra.add (negPair74 (rb.num 5))).add
    (negPair74 (rz.num 13))).add (negPair74 ((p.num 48).add (q.num 3840)))
  have der := con.zero g (by simp only [Nat.cast_ofNat];linear_combination -eq)
  simp only [Nat.cast_ofNat] at der
  have e : u*s^2*(4*c+7*w^2-40*s)+768*P+107520*Q=0 := by
    apply mul_right_injective₀ nx
    linear_combination -2*der + 4*x*eq
  have ca : Pair74 h O η 1 (4*c+7*w^2) 0 := by
    convert (c1.num 4).add ((w1.fixed w1).num 7) using 1 <;> ring
  have pa : Pair74 h O η M (u*s^2*(4*c+7*w^2)) (-4*x*(u*s^2*(4*c+7*w^2))) := by
    convert ca.times a0 using 1 <;> ring
  have pb : Pair74 h O η M (40*u*s^3) (-6*x*(40*u*s^3)) := by
    convert rb.num 40 using 1 <;> ring
  have pc : Pair74 h O η M (768*P) (6*x*(768*P)) := by
    convert p.num 768 using 1; ring
  have pd : Pair74 h O η M (107520*Q) (12*x*(107520*Q)) := by
    convert q.num 107520 using 1; ring
  have last := erase74 h g nx pa pb pc pd (by linear_combination e)
  exact ⟨e,by linear_combination last⟩

end QSR.Integration.Ord.AxisField.Lower
