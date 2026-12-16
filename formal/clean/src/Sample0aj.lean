import Law0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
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
  nz : ShearGd.Z h i≠0
  iz : Reduces O (ShearGd.Z h i)⁻¹ 0
  zz : Reduces O (s*ShearGd.Z h i) 0
  zw : Reduces O (s*Z₂ h i) 1
  mp : Reduces O (s*P h i) 0
  qn : Reduces O (N h i / ShearGd.Z h i) ((β:ResidueField O)-1)
  dz : Reduces O (s*δ (ShearGd.Z h i) / ShearGd.Z h i) ((β:ResidueField O)-1)
  lo : 0<β
  hi : β<1
  real_pair : ∀ {l q : ℝ}, label co l^2-6*ι*label co q=0 → l=0 ∧ q=0

theorem sample_of_locus {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    {ξ : ResidueField O} (f : Locus h O e i ι ξ 1 1 0)
    (tag0 : ξ=2*ι*label f.co m.a) (out : ShearGd.Z h i∉O) :
    ∃ β, Sample h O (-e) i ι β := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := f.ne
  have ni := f.ni
  have na := f.na
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have ra : Reduces O (realInclusion m.a) (label f.co m.a) := f.co.specialize _
  have nz : ShearGd.Z h i≠0 := fun z => out (z.symm ▸ O.zero_mem)
  have iz : Reduces O (ShearGd.Z h i)⁻¹ 0 :=
    (small_iff (inv_ne_zero nz)).mpr (by rwa [inv_inv])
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
  have logn : Reduces O (-e*N h i) 0 := by
    have sn := (f.ri.mul f.bk).mul (f.faint (.inl rfl))
    rw [mul_zero] at sn
    convert sn using 1
    unfold N Q
    field_simp
    ring
  have mp : Reduces O (-e*P h i) 0 := by
    convert (((two.mul f.rx.neg).sub zz).sub zw).sub logn using 1
    · unfold P;ring
    · ring
  obtain ⟨w,sw⟩ : ∃ w, Reduces O (e*δ (ShearGd.Z h i)/ShearGd.Z h i) w :=
    ⟨_,Reduces.self (⟨_,f.lg _ f.mz⟩:O)⟩
  obtain ⟨t,ht,rfl⟩ := f.strict_pole gen rank f.mz out sw
  have dv : Reduces O (e*δ (-e*ShearGd.Z h i)/(-e*ShearGd.Z h i)) (-1+(t:ResidueField O)) := by
    convert f.re.add sw using 1
    rw [Derivation.leibniz,map_neg,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  obtain ⟨β,hβ,eβ⟩ := f.strict gen rank _ (mul_mem (neg_mem f.me) f.mz)
    (mul_ne_zero (neg_ne_zero.mpr ne) nz) zz _ dv
  have eq : β=1-t := by
    have eq : (β:ResidueField O)=1-t := by linear_combination -eβ
    exact_mod_cast eq
  have dz : Reduces O (-e*δ (ShearGd.Z h i)/ShearGd.Z h i) ((β:ResidueField O)-1) := by
    rw [neg_mul,neg_div,eq,Rat.cast_sub,Rat.cast_one,sub_right_comm,sub_self,zero_sub]
    exact sw.neg
  have qn : Reduces O (N h i / ShearGd.Z h i) ((β:ResidueField O)-1) := by
    have hq : q68 h∈O := O.toSubring.mul_mem (f.co _) (f.co _)
    have sm := smulW1f f.te (O.toSubring.mul_mem hq (as_member iz))
    have rel := ((dz.add zz).sub sm).div (zw.sub zz) (by rw [sub_zero];exact one_ne_zero)
    simp only [sub_zero,div_one,add_zero] at rel
    have nz' : -e*Z₂ h i- -e*ShearGd.Z h i≠0 := by
      intro bad
      have ti := zw.sub zz
      rw [bad,sub_zero] at ti
      exact one_ne_zero (ti.unique (Reduces.zero O))
    convert rel using 1
    rw [lawZ f.toRotation,eq_div_iff nz']
    field_simp
    ring
  have lg : LogW1e h O (-e) := by
    intro x hx
    rw [neg_mul,neg_div]
    exact O.toSubring.neg_mem (f.lg x hx)
  have st : Still75 h O (-e) := by
    intro x hx hx0
    rw [neg_mul]
    simpa only [neg_zero] using (f.still x hx hx0).neg
  exact ⟨β,f.toRotation,f.co,neg_mem f.me,neg_ne_zero.mpr ne,
    by simpa only [neg_zero] using f.te.neg,
    by rw [map_neg];simpa only [neg_neg] using f.re.neg,lg,st,f.ri,f.sqi,nz,iz,zz,zw,
    mp,qn,dz,hβ,by linarith,f.real_pair⟩

end QSR.Integration.Ord.AxisField.Lower.Double0aj
