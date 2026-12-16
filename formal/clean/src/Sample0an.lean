import Level0aj
import Rates0an
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open Time0s EndW0r Time0t

open Double0aj (Z₂ N P lawZ memP memN records falling tag tag_ne)

structure Sample (h : Ready u m) (O : ValuationSubring K) (s i : K)
    (ι : ResidueField O) (β : ℚ) : Prop extends Rotation h i where
  co : ConstantsIn O
  ms : s∈intrinsic h
  ns : s≠0
  ts : Reduces O s 0
  ds : Reduces O (δ s) 1
  lg : LogW1e h O s
  still : Still75 h O s
  ri : Reduces O i ι
  sqi : ι^2= -1
  nz : N h i≠0
  iz : Reduces O (s/N h i) 0
  zz : Reduces O (N h i) 0
  zw : Reduces O (s*Z₂ h i) 1
  mp : Reduces O (s*P h i) 0
  dz : Reduces O (s*δ (N h i) / N h i) ((β:ResidueField O)-1)
  no : β≠2
  mz0 : ShearGd.Z h i∈O

theorem sample_of_locus {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    {ξ : ResidueField O} (f : Locus h O e i ι ξ 1 1 0)
    (tag0 : ξ=2*ι*label f.co m.a) (mz0 : ShearGd.Z h i∈O) (out : Q h i∉O) :
    ∃ β, Sample h O (-e) i ι β := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  have ni := f.ni
  have na := f.na
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have ra : Reduces O (realInclusion m.a) (label f.co m.a) := f.co.specialize _
  have nq : Q h i≠0 := fun q => out (q.symm ▸ O.zero_mem)
  have nij : i≠0 := f.ri.nonzero ni
  have exactN : N h i= -(i*(k h^2)*(Q h i)) := by
    unfold N Q;field_simp;ring
  have nz : N h i≠0 := by
    rw [exactN];exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero nij (pow_ne_zero 2 nk)) nq)
  have nξ : ξ≠0 := tag0.symm ▸ mul_ne_zero (mul_ne_zero (by norm_num) ni) na
  have iz : Reduces O (-e/N h i) 0 := by
    have small : Reduces O (Q h i)⁻¹ 0 := (small_iff (inv_ne_zero nq)).mpr (by rwa [inv_inv])
    have v := ((f.ri.mul f.bk).inv (mul_ne_zero ni nξ)).mul small
    rw [mul_zero] at v
    convert v using 1
    rw [exactN];field_simp
  have zz : Reduces O (-e*ShearGd.Z h i) 0 := by rw [neg_mul];simpa only [neg_neg] using f.rz.neg
  have zw : Reduces O (-e*Z₂ h i) 1 := by
    have nξ : ξ≠0 := tag0.symm ▸ mul_ne_zero (mul_ne_zero (by norm_num) ni) na
    have r1 := ((two.mul f.ri).mul ra).div f.bk nξ
    rw [←tag0,div_self nξ] at r1
    have v := zz.add r1
    rw [zero_add] at v
    convert v using 1
    unfold Z₂ A
    field_simp
    ring
  have rn : Reduces O (N h i) 0 := by
    have hq : q68 h∈O := O.toSubring.mul_mem (f.co _) (f.co _)
    have low := smulW1f f.te (O.toSubring.add_mem (O.pow_mem mz0 2) hq)
    have dz := f.still _ f.mz mz0
    have v := (dz.add low).div (zz.sub zw) (by norm_num)
    rw [zero_add,zero_div] at v
    have diff : -e*ShearGd.Z h i - -e*Z₂ h i≠0 := (zz.sub zw).nonzero (by norm_num)
    convert v using 1
    rw [lawZ f.toRotation,eq_div_iff diff]
    ring
  have logn : Reduces O (-e*N h i) 0 := by
    simpa only [neg_zero,zero_mul] using f.te.neg.mul rn
  have mp : Reduces O (-e*P h i) 0 := by
    convert (((two.mul f.rx.neg).sub zz).sub zw).sub logn using 1
    · unfold P;ring
    · ring
  obtain ⟨w,sw⟩ : ∃ w, Reduces O (e*δ (Q h i)/Q h i) w :=
    ⟨_,Reduces.self (⟨_,f.lg _ f.mq⟩:O)⟩
  obtain ⟨t,ht,rfl⟩ := f.strict_pole gen rank f.mq out sw
  have dn : Reduces O (-e*δ (N h i) / N h i) (((2-t:ℚ):ResidueField O)-1) := by
    convert (two.mul f.rx.neg).sub sw using 1
    · rw [exactN,map_neg,Derivation.leibniz,Derivation.leibniz δ i,f.di,show δ (k h^2)=2*X h*k h^2 from du h]
      simp only [smul_eq_mul]
      field_simp
      ring
    push_cast
    ring
  have lg : LogW1e h O (-e) := by
    intro x hx
    rw [neg_mul,neg_div]
    exact O.toSubring.neg_mem (f.lg x hx)
  have st : Still75 h O (-e) := by
    intro x hx hx0
    rw [neg_mul]
    simpa only [neg_zero] using (f.still x hx hx0).neg
  exact ⟨2-t,f.toRotation,f.co,neg_mem f.me,neg_ne_zero.mpr ne,
    by simpa only [neg_zero] using f.te.neg,
    by rw [map_neg];simpa only [neg_neg] using f.re.neg,lg,st,f.ri,f.sqi,nz,iz,rn,zw,
    mp,dn,by linarith,mz0⟩

end QSR.Integration.Ord.AxisField.Lower.Finite0an
