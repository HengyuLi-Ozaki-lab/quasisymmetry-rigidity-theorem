import TranslateI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChangeI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open First2z

theorem no_jet (g : Tangent69 h O (X h)⁻¹) (co : ConstantsIn O) (s : ℂ)
    (nt : t≠0) (dt : Pair74 h O (X h)⁻¹ 1 t (4*t))
    (dw : Pair74 h O (X h)⁻¹ 1 w 0)
    (mz : z2g h s ∈ intrinsic h) (nz : z2g h s ≠ 0) (na : First2x.amp h s ≠ 0)
    (pp : Reduces O (P h) (-2)) (mc : Reduces O (centre h s) 2)
    (hd : Reduces O (First2x.shift h s/First2x.amp h s)
      (1024*putConstant co (-s/4)/t^3+16-64*w/t))
    (coef : Reduces O (forcing h s) (2048*putConstant co (-s/4)/t^3-16))
    {c₁ c₂ Y : ResidueField O}
    (d₁ : Pair74 h O (X h)⁻¹ 1 c₁ 0) (d₂ : Pair74 h O (X h)⁻¹ 1 c₂ 0)
    (rd : Reduces O (offset h s) Y)
    (jet : t^3*Y=69*t^3+c₁*t^2+c₂*t-384*putConstant co (-s/4)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have dy := ((((two.mul pp).sub (two.mul mc)).mul rd).add
      ((pp.mul hd).div four (by norm_num))).add coef
  rw [←drift h s nz na] at dy
  have pd := Pair74.cst (h:=h) (η:=(X h)⁻¹) co (-s/4)
  have py : Pair74 h O (X h)⁻¹ 1 Y
      ((2*(-2)-2*2)*Y+(-2)*(1024*putConstant co (-s/4)/t^3+16-64*w/t)/4+
        (2048*putConstant co (-s/4)/t^3-16)) :=
    ⟨_,mem_offset h s mz,by rw [one_mul];exact rd,by rw [one_mul];exact dy⟩
  apply transport g co nt dt dw pd d₁ d₂ py jet
  · generalize putConstant co (-s/4) = I
    have l := div_mul_cancel₀ (1024*I) (pow_ne_zero 3 nt)
    have a := div_mul_cancel₀ (64*w) nt
    have b := div_mul_cancel₀ (2048*I) (pow_ne_zero 3 nt)
    linear_combination -l + t^2*a + 2*b

theorem corrected (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) (nw : w≠0) (rels : ObservationsN h O co s n w t) :
    n=2 ∧ Reduces O (First2x.shift h s/First2x.amp h s)
      (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ThirdN h O co s w t := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨a,na,_,np,dw,dt⟩ := coordinates r st g hw hu face dq data pole hp hq hn
  obtain ⟨bn,_⟩ := in_family g data hp hq
  obtain ⟨ru,_,f,mc,dc⟩ := changes g face data hp bn
  have nN : ampN h s≠0 := by rw [f];exact mul_ne_zero na (ru.nonzero one_ne_zero)
  have aN : Reduces O (ampN h s) 0 := by
    rw [f];simpa only [zero_mul] using a.mul ru
  obtain ⟨two,hd⟩ := readN face.nt nw hn np aN nN rels
  subst n
  have hdL := take_H co s ru f hd dc
  refine ⟨rfl,hdL,?_⟩
  intro j
  obtain ⟨c₁,c₂,Y,d₁,d₂,rd,jet⟩ := thirdN face.nt nw nN j
  obtain ⟨y,ry,obs⟩ := take_Y co s face.nt ru f rd mc jet
  have coef := Force2aa.actual r rows st g hw hu face dq data pole hp hq rfl
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have p0 := face.curvature
  rw [hp] at p0
  exact no_jet g co s face.nt dt dw mz data.nonzero na p0 data.rate hdL coef d₁ d₂ ry obs

end QSR.Integration.Ord.AxisField.Lower.ChangeI
