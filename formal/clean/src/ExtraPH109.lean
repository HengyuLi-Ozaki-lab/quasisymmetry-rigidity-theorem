import ExtraCoordsG109
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 47000000
set_option maxRecDepth 16000

/-- Cancel the clock before reducing any individual term of the low rows. -/
private theorem scalarPH109 {ρ Z : K} (a c D Y : K) (nr : ρ ≠ 0) :
    c*(ρ*Y/D/Z)/(ρ*Z/(2*a)) = c*(2*a)*(Y/Z^2/D) := by
  rw [div_div_eq_mul_div,show c*(ρ*Y/D/Z)*(2*a)=ρ*(c*(Y/D/Z)*(2*a)) by ring,
    mul_div_mul_left _ _ nr]
  ring

/-- The mixed xy part of H1 survives the projection. -/
private theorem middlePH109 {a : K} (I X Y c l Z : K) (na : a ≠ 0) :
    2*I*a^2*(X*((a^2)⁻¹*(2*c+(6*Y+a*l)))/Z^2) =
      (2*X/Z)*(I*(2*c+a*l)*Z⁻¹+3*(2*I*Y/Z)) := by
  calc
    _ = (a^2*(a^2)⁻¹)*((2*X/Z)*(I*(2*c+a*l)*Z⁻¹+3*(2*I*Y/Z))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 na),one_mul]

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


noncomputable def lowP109 : Term55 :=
  .mul outer100 (pair97 false 0 0)

noncomputable def lowH109 : Term55 :=
  .add (.mul part101H0 (pair97 false 0 0)) (.add (.mul part101H1 (pair97 false 0 1)) (.mul part101H4 (pair97 true 0 1)))

theorem extraPH109 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let _A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let D := disc94 h r
    let I := algebraMap ℂ K i;
    E ≠ 0 → Reduces O E 0 → Reduces O T 0 → Reduces O V 0 → Reduces O U 0 →
    Reduces O (2*a*(ρ^1*read55 h r lowP109/D/Z)/E) 0 ∧
    Reduces O (-2*I*a*(ρ^2*read55 h r lowH109/D/Z)/E) (-3) := by
  intro a A Z J ρ E T V U D I _ _ rt _ _
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨low,_,pair⟩ := unitsG109 h r st tan hw hu nx sm chart
  obtain ⟨ii,_,_,nX,nd,_,_,_,_,fac,nZ,nJ,rZ,rJ,_,rate,_⟩ := chart
  change Z*J=D at fac
  change Z ≠ 0 at nZ
  change J ≠ 0 at nJ
  have nD : D ≠ 0 := fac ▸ mul_ne_zero nZ nJ
  have nz₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz₁
  have rz : ρ*δ Z=Z := div_mul_cancel₀ _ nz₁
  have tj : T*J=ρ*δ J := div_mul_cancel₀ _ nJ
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have ri : Reduces O I (putConstant co i) := co.specialize _
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have na : a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have lead := mul_ne_zero two_ne_zero nX
  have iz : Reduces O Z⁻¹ 0 := by
    have q := (st.pow 2).div rZ lead
    rw [zero_pow (by decide : 2 ≠ 0),zero_div] at q
    rw [← one_div,← mul_div_mul_left 1 Z nA,mul_one]
    exact q
  have jz : Reduces O (J/Z) 0 := by
    have q := rJ.div rZ lead
    rw [zero_div,mul_div_mul_left _ _ nA] at q
    exact q
  have repr {x : K} (mem : x ∈ O) : ∃ q, Reduces O x q :=
    ⟨_,Reduces.self (⟨_,mem⟩ : O)⟩
  obtain ⟨_,pair00⟩ := repr (pair false 0 0)
  obtain ⟨_,pair01⟩ := repr (pair true 0 1)
  change Reduces O (ρ^0*read55 h r (pair97 false 0 0)/D) _ at pair00
  change Reduces O (ρ^1*read55 h r (pair97 true 0 1)/D) _ at pair01
  rw [pow_zero,one_mul] at pair00
  rw [pow_one] at pair01
  constructor
  · have q := ((two.mul ra).mul (two.mul ra)).mul
      ((low 0 outer100 (by decide +kernel)).mul pair00)
    rw [pow_zero,one_mul,zero_mul,mul_zero] at q
    change Reduces O (2*a*(ρ^1*(read55 h r outer100*read55 h r (pair97 false 0 0))/D/Z)/
      (ρ*Z/(2*a))) 0
    rw [pow_one,scalarPH109 a _ _ _ nr]
    convert q using 1
    ring
  have x : Z+J = 2*read55 h r (vec97 0).1 := by
    obtain ⟨p,q⟩ := split_vec97 h r i 0
    rw [Function.iterate_zero_apply] at p q
    unfold Z J
    rw [p,q]
    ring
  have y : Z-J = 2*I*read55 h r (vec97 0).2 := by
    obtain ⟨p,q⟩ := split_vec97 h r i 0
    rw [Function.iterate_zero_apply] at p q
    unfold Z J I
    rw [p,q]
    ring
  have rx : Reduces O (2*read55 h r (vec97 0).1/Z) 1 := by
    rw [← x,add_div,div_self nZ]
    simpa only [add_zero] using (Reduces.one O).add jz
  have ry : Reduces O (2*I*read55 h r (vec97 0).2/Z) 1 := by
    rw [← y,sub_div,div_self nZ]
    simpa only [sub_zero] using (Reduces.one O).sub jz
  have c : Reduces O (realInclusion (r.p₂ 2)) _ := co.specialize (r.p₂ 2:ℂ)
  have l : Reduces O (realInclusion m.lam) _ := co.specialize (m.lam:ℂ)
  have main : Reduces O (2*I*a^2*(read55 h r part101H1/Z^2)) 3 := by
    change Reduces O (2*I*a^2*(read55 h r (vec97 0).1*((a^2)⁻¹*
      (2*realInclusion (r.p₂ 2)+(6*read55 h r (vec97 0).2+a*realInclusion m.lam)))/Z^2)) 3
    rw [middlePH109 _ _ _ _ _ _ na]
    have q := rx.mul (((ri.mul ((two.mul c).add (ra.mul l))).mul iz).add (three.mul ry))
    rwa [mul_zero,mul_one,zero_add,one_mul] at q
  have rp : Reduces O (2*(ρ*read55 h r (pair97 false 0 1)/D)) 1 := by
    have eq : 2*(ρ*read55 h r (pair97 false 0 1)/D)=T+1 := by
      rw [← mul_div_assoc,mul_left_comm (2:K),(split_pair97 h r ii 0 1).1,
        Function.iterate_zero_apply,Function.iterate_zero_apply,div_eq_iff nD,← fac]
      change ρ*(Z*δ J+δ Z*J)=(T+1)*(Z*J)
      linear_combination J*rz-Z*tj
    rw [eq]
    simpa only [zero_add] using rt.add (Reduces.one O)
  have scale := ((two.neg.mul ri).mul ra).mul (two.mul ra)
  have q₀ := scale.mul ((low 1 part101H0 (by decide +kernel)).mul pair00)
  have q₄ := scale.mul ((low 0 part101H4 (by decide +kernel)).mul pair01)
  have q := q₀.add ((main.mul rp).neg.add q₄)
  simp only [pow_zero,pow_one,one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero] at q
  change Reduces O (-2*I*a*(ρ^2*(read55 h r part101H0*read55 h r (pair97 false 0 0)+
    (read55 h r part101H1*read55 h r (pair97 false 0 1)+
      read55 h r part101H4*read55 h r (pair97 true 0 1)))/D/Z)/(ρ*Z/(2*a))) (-3)
  rw [pow_two ρ,mul_assoc ρ ρ,scalarPH109 a _ _ _ nr]
  convert q using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
