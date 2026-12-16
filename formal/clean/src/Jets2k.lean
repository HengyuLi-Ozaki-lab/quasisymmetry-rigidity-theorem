import Common2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

theorem actualX2k {η u p x : K} (du : p=η^2*δ u) (de : δ η= -p)
    (hx : x=η*δ p-v2k p) :
    η^3*δ (δ u)=f2k p x ∧ η^4*δ (δ (δ u))=j2k p x (η*δ x) := by
  have m1 : η*δ p=q2k p x := by rw [hx,q2k]; ring
  have m2 : η*δ (q2k p x)=dq2k p x (η*δ x) := by
    have dc (n : ℂ) : δ (algebraMap ℂ K n) = 0 := δ.map_algebraMap n
    have c : δ (2:K)=0 := by simpa only [map_ofNat] using dc 2
    unfold q2k v2k
    rw [map_add,Derivation.leibniz,map_add,map_neg,c]
    simp only [smul_eq_mul,dq2k]
    linear_combination (-2*p-2)*m1
  have first : η^3*δ (δ u)=f2k p x := by
    have d := congrArg δ du
    rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,
      smul_eq_mul,de] at d
    norm_num at d
    unfold f2k
    linear_combination -η*d + m1 - 2*p*du
  refine ⟨first,?_⟩
  have dc : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have d := congrArg δ first
  rw [Derivation.leibniz,Derivation.leibniz_pow,f2k,map_add,Derivation.leibniz,
    Derivation.leibniz_pow,dc] at d
  simp only [smul_eq_mul,nsmul_eq_mul,de] at d
  norm_num at d
  unfold j2k
  unfold f2k at first
  linear_combination η*d + 3*p*first + m2 + 4*p*m1

theorem actualZ2k {η z p x y : K} (nz : z≠0) (de : δ η= -p)
    (hx : x=η*δ p-v2k p) (hy : y=p+z⁻¹*η*δ z-(p+2)) :
    η*δ z = z*d2k p y ∧
    η^2*δ (δ z) = z*g2k p x y (η*δ y) ∧
    η^3*δ (δ (δ z)) = z*i2k p x y (η*δ x) (η*δ y) (η*δ (η*δ y)) := by
  have dc : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have c4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have m1 : η*δ p=q2k p x := by rw [hx,q2k];ring
  have u1 : η*δ z = z*d2k p y := by
    unfold d2k
    rw [hy]
    field_simp
    ring
  have u2 : η^2*δ (δ z) = z*g2k p x y (η*δ y) := by
    have d := congrArg δ u1
    rw [Derivation.leibniz,Derivation.leibniz,de,d2k,map_add,dc] at d
    simp only [smul_eq_mul] at d
    unfold g2k d2k n2k
    unfold d2k at u1
    linear_combination η*d + (p+2+y)*u1
  refine ⟨u1,u2,?_⟩
  have d := congrArg δ u2
  rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz,g2k,map_add,
    Derivation.leibniz _ (n2k p y) (d2k p y),n2k,d2k,de] at d
  simp only [map_add,smul_eq_mul,nsmul_eq_mul,dc,c4] at d
  norm_num at d
  unfold i2k g2k d2k n2k
  unfold g2k d2k n2k at u2
  unfold d2k at u1
  rw [Derivation.leibniz δ η (δ y),smul_eq_mul,smul_eq_mul]
  linear_combination η*d + 2*p*u2 + (η*δ y+(p+2+y)*(2+y))*u1 + z*(2+y)*m1

end QSR.Integration.Ord.AxisField.Lower
