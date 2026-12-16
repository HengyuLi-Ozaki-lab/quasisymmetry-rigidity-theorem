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
variable {f y : ResidueField O}
theorem root (co : ConstantsIn O) {x : ResidueField O}
    (eq : x^2+label co m.a^2=0) :
    ∃ (i : K) (ι : ResidueField O), Rotation h i ∧ Reduces O i ι ∧ x+ι*label co m.a=0 := by
  let a := label co m.a
  let v := putConstant co Complex.I
  have vs : v^2= -1 := by rw [show v=putConstant co Complex.I from rfl,
    ←map_pow,Complex.I_sq,map_neg,map_one]
  have pick : ∃ j : ℂ, j^2= -1 ∧ x+putConstant co j*a=0 := by
    have b : (x+v*a)*(x-v*a)=0 := by
      change x^2+a^2=0 at eq
      linear_combination eq-a^2*vs
    rcases mul_eq_zero.mp b with p|p
    · exact ⟨Complex.I,Complex.I_sq,p⟩
    exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],
        by rw [map_neg,neg_mul,←sub_eq_add_neg];exact p⟩
  obtain ⟨j,sj,hj⟩ := pick
  exact ⟨algebraMap ℂ K j,putConstant co j,⟨by rw [←map_pow,sj,map_neg,map_one],
    Derivation.map_algebraMap _ _,(intrinsic h).algebraMap_mem j⟩,co.specialize j,hj⟩

theorem FlowTag (g : Flow h O f y) (ri : Reduces O i ι) :
    Reduces O (k h^2*ShearGd.Z h i) (y+ι*label g.co m.a) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  convert g.my.add (ri.mul (g.co.specialize (m.a:ℂ))) using 1
  change k h^2*(W h+i*(realInclusion m.a/k h^2))=k h^2*W h+i*realInclusion m.a
  field_simp
  ring

theorem unit_clock (g : Flow h O f y) (nf : f≠0)
    (rot : Rotation h i) (ri : Reduces O i ι) (rel : y+ι*label g.co m.a=v*f) :
    ∃ e, Locus h O e i ι (-f) 1 1 v := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  let U := k h^2
  let F := δ U
  have nU := pow_ne_zero 2 nk
  have mu : U∈intrinsic h := pow_mem mk _
  have mf : F∈intrinsic h := intrinsic_stable h _ mu
  have df : Reduces O F f := g.df
  have nF : F≠0 := by intro u;rw [u] at df;exact nf (df.unique (Reduces.zero O))
  have su : Reduces O U 0 := by simpa only [zero_pow (by decide : 2≠0)] using g.hk.pow 2
  let e := -(U/F)
  have ne : e≠0 := neg_ne_zero.mpr (div_ne_zero nU nF)
  have me : e∈intrinsic h := neg_mem (div_mem mu mf)
  have te : Reduces O e 0 := by simpa only [zero_div,neg_zero] using (su.div df nf).neg
  have nD : F⁻¹∈O := by
    have d := as_member ((Reduces.one O).div df nf)
    rwa [one_div] at d
  have lg : LogW1e h O e := by
    intro s ms
    convert O.toSubring.mul_mem (g.lg s ms) (O.toSubring.neg_mem nD) using 1
    unfold e U
    ring
  have all : Still75 h O e := by
    intro s ms h0
    convert smulW1f (g.still _ ms h0) (O.toSubring.neg_mem nD) using 1
    unfold e U
    ring
  have re : Reduces O (δ e) (-1) := by
    have dz := all _ mf (as_member df)
    have v1 := dz.div df nf
    have z : δ e= -1-e*δ F/F := by
      rw [show e= -(U/F) from rfl,map_neg,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,show δ U=F from rfl]
      field_simp
      ring
    rw [z]
    simpa only [zero_div,sub_zero] using (Reduces.one O).neg.sub v1
  have rx : Reduces O (e*X h) (-(1/2)) := by
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
    have z : e*X h= -(1/2) := by
      have eq : F=2*X h*U := du h
      apply mul_right_cancel₀ nF
      rw [show e= -(U/F) from rfl]
      field_simp
      linear_combination -F*eq
    rw [z]
    exact ((Reduces.one O).div two (by norm_num)).neg
  have bk : Reduces O (k h^2/e) (-f) := by
    convert df.neg using 1
    unfold e U
    field_simp;ring
  have rz : Reduces O (e*ShearGd.Z h i) (-v) := by
    have q := FlowTag g ri
    rw [rel] at q
    have a := (q.div df nf).neg
    rw [mul_div_cancel_right₀ _ nf] at a
    convert a using 1
    unfold e U
    ring
  exact ⟨e,rot,g.co,g.hk,me,ne,te,lg,all,ri,re,rx,rz,bk⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
