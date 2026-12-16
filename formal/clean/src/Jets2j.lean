import Common2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

theorem actualX2j {η u p x : K} (du : p=η^2*δ u) (de : δ η= -p)
    (hx : x=η*δ p-v2j p) :
    η^3*δ (δ u)=f2j p x ∧ η^4*δ (δ (δ u))=j2j p x (η*δ x) := by
  have m1 : η*δ p=q2j p x := by rw [hx,q2j]; ring
  have m2 : η*δ (q2j p x)=dq2j p x (η*δ x) := by
    have dc (n : ℂ) : δ (algebraMap ℂ K n) = 0 := δ.map_algebraMap n
    have c : δ (2:K)=0 := by simpa only [map_ofNat] using dc 2
    unfold q2j v2j
    rw [map_add,Derivation.leibniz,Derivation.leibniz,map_add,map_add,map_neg,c,Derivation.map_one_eq_zero]
    simp only [smul_eq_mul,dq2j]
    linear_combination (-4*p-6)*m1
  have first : η^3*δ (δ u)=f2j p x := by
    have d := congrArg δ du
    rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,
      smul_eq_mul,de] at d
    norm_num at d
    unfold f2j
    linear_combination -η*d + m1 - 2*p*du
  refine ⟨first,?_⟩
  have dc : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have d := congrArg δ first
  rw [Derivation.leibniz,Derivation.leibniz_pow,f2j,map_add,Derivation.leibniz,
    Derivation.leibniz_pow,dc] at d
  simp only [smul_eq_mul,nsmul_eq_mul,de] at d
  norm_num at d
  unfold j2j
  unfold f2j at first
  linear_combination η*d + 3*p*first + m2 + 4*p*m1

theorem actualZ2j {η z p x y : K} (nz : z≠0) (de : δ η= -p)
    (hx : x=η*δ p-v2j p) (hy : y=p+z⁻¹*η*δ z-2*(p+2)) :
    η*δ z = z*d2j p y ∧
    η^2*δ (δ z) = z*g2j p x y (η*δ y) ∧
    η^3*δ (δ (δ z)) = z*i2j p x y (η*δ x) (η*δ y) (η*δ (η*δ y)) := by
  have dc : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have c4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have m1 : η*δ p=q2j p x := by rw [hx,q2j];ring
  have m2 : η*δ (q2j p x)=dq2j p x (η*δ x) := by
    unfold q2j v2j
    rw [map_add,Derivation.leibniz,Derivation.leibniz,map_add,map_add,map_neg,dc,Derivation.map_one_eq_zero]
    simp only [smul_eq_mul,dq2j]
    linear_combination (-4*p-6)*m1
  have u1 : η*δ z = z*d2j p y := by
    unfold d2j
    rw [hy]
    field_simp
    ring
  have u2 : η^2*δ (δ z) = z*g2j p x y (η*δ y) := by
    have d := congrArg δ u1
    rw [Derivation.leibniz,Derivation.leibniz,de,d2j,map_add,map_add,c4] at d
    simp only [smul_eq_mul] at d
    unfold g2j d2j n2j
    unfold d2j at u1
    linear_combination η*d + (2*p+4+y)*u1 + z*m1
  refine ⟨u1,u2,?_⟩
  have d := congrArg δ u2
  rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz,g2j,map_add,map_add,
    Derivation.leibniz _ (n2j p y) (d2j p y),n2j,d2j,map_add,map_add,map_add,Derivation.leibniz δ 2 (p+2),de] at d
  simp only [map_add,smul_eq_mul,nsmul_eq_mul,dc,c4] at d
  norm_num at d
  unfold i2j g2j d2j n2j
  unfold g2j d2j n2j at u2
  unfold d2j at u1
  rw [Derivation.leibniz δ η (δ y),smul_eq_mul,smul_eq_mul]
  linear_combination η*d + 2*p*u2 + (q2j p x+η*δ y+(2*(p+2)+y)*(p+4+y))*u1 +
    z*m2 + z*(2*(p+4+y)+(2*(p+2)+y))*m1

end QSR.Integration.Ord.AxisField.Lower
