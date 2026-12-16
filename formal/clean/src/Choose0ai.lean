import Scale0ai

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t
theorem can_pair {x y : K} (co : ConstantsIn O) (mx : x∈intrinsic h)
    (my : y∈intrinsic h) (out : y∉O)
    (sx : Reduces O (k h^2*x) 0) (sy : Reduces O (k h^2*y) 0) :
    ∃ u, u∈intrinsic h ∧ u≠0 ∧ Reduces O u 0 ∧ Reduces O (k h^2/u) 0 ∧
      u*x∈O ∧ u*y∈O ∧ (u*x= -1 ∨ u*y= -1) := by
  have ny : y≠0 := by intro z;apply out;rw [z];exact O.zero_mem
  have iy : Reduces O y⁻¹ 0 := (small_iff (inv_ne_zero ny)).mpr (by rwa [inv_inv])
  have inv (t : K) : k h^2/(-t⁻¹)= -(k h^2*t) := by
    rw [div_neg,div_inv_eq_mul]
  have one : (-1:K)∈O := O.toSubring.neg_mem O.one_mem
  by_cases good : y⁻¹*x∈O
  · have unit : -y⁻¹*y= -1 := by rw [neg_mul,inv_mul_cancel₀ ny]
    refine ⟨-y⁻¹,neg_mem (inv_mem my),neg_ne_zero.mpr (inv_ne_zero ny),
      by simpa only [neg_zero] using iy.neg,?_,?_,unit.symm ▸ one,.inr unit⟩
    · rw [inv];simpa only [neg_zero] using sy.neg
    rw [neg_mul];exact O.toSubring.neg_mem good
  have nx : x≠0 := by intro z;apply good;rw [z,mul_zero];exact O.zero_mem
  have ixy : Reduces O (y⁻¹*x)⁻¹ 0 :=
    (small_iff (inv_ne_zero (mul_ne_zero (inv_ne_zero ny) nx))).mpr (by rwa [inv_inv])
  rw [mul_inv_rev,inv_inv] at ixy
  have ix : Reduces O x⁻¹ 0 := by
    convert smulW1f iy (as_member ixy) using 1
    field_simp
  have unit : -x⁻¹*x= -1 := by rw [neg_mul,inv_mul_cancel₀ nx]
  refine ⟨-x⁻¹,neg_mem (inv_mem mx),neg_ne_zero.mpr (inv_ne_zero nx),
    by simpa only [neg_zero] using ix.neg,?_,unit.symm ▸ one,?_,.inl unit⟩
  · rw [inv];simpa only [neg_zero] using sx.neg
  rw [neg_mul];exact O.toSubring.neg_mem (as_member ixy)

theorem first_frame {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (co : ConstantsIn O) (ik : Reduces O (k h) 0)
    (rot : Rotation h i) (ri : Reduces O i ι)
    (sx : Reduces O (k h^2*X h) 0)
    (sy : Reduces O (k h^2*ShearGd.Z h i) 0)
    (out : ShearGd.Z h i∉O) :
    ∃ e J d v, Locus h O e i ι 0 J d v ∧ (e*X h= -1 ∨ e*ShearGd.Z h i= -1) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨e,me,ne,te,bk,ix,iz,sat⟩ := can_pair co (ShearGc.xmem h) rot.mz out sx sy
  have pole := (small_iff nk).mp ik
  have eq : e*δ ((k h)⁻¹)/(k h)⁻¹= -(e*X h) := by
    rw [Derivation.leibniz_inv,smul_eq_mul];unfold X;field_simp;ring
  obtain ⟨lg,all⟩ := pole_clockW0 gen rank co (inv_mem mk) pole
    (show e*δ ((k h)⁻¹)/(k h)⁻¹∈O by rw [eq];exact O.toSubring.neg_mem ix)
  obtain ⟨b,hb⟩ : ∃ b, Reduces O (e*δ e/e) b :=
    ⟨_,Reduces.self (⟨_,lg _ me⟩:O)⟩
  rw [mul_div_cancel_left₀ _ ne] at hb
  obtain ⟨x,hx⟩ : ∃ x, Reduces O (e*X h) x := ⟨_, Reduces.self (⟨_,ix⟩:O)⟩
  obtain ⟨z,hz⟩ : ∃ z, Reduces O (e*ShearGd.Z h i) z := ⟨_, Reduces.self (⟨_,iz⟩:O)⟩
  exact ⟨e,-b,-2*x,-z,⟨rot,co,ik,me,ne,te,lg,all,ri,by rwa [neg_neg],
    by rw [show -(-2*x/2)=x by ring];exact hx,by rwa [neg_neg],bk⟩,sat⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
