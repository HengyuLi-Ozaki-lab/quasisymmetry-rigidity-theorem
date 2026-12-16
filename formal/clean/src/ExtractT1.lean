import JointCases156
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}


theorem extractT1 (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O (X h)⁻¹ 1) (ok : X h/k h∈O)
    {z : K} {c : ResidueField O}
    (low : z/((X h)⁻¹)^3∈O)
    (hr : let e := (X h)⁻¹
          ∀ {f d : K} {i j y : ResidueField O}, f∈O → f≠0 → f*d=e → Reduces O d y →
          Reduces O (bendN1q h e/(e*f)) i → Reduces O (corrN1q h e/(e*f)) j →
          Reduces O (z/(e*f)) (-11520*(i+4*j)+y*(-9216*c))) :
    GainsN1s h O ∧ c=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨mv,_,_⟩ := boundedN1p r rows g ok
  let e := (X h)⁻¹
  let b := bendN1q h e
  let x := corrN1q h e
  obtain ⟨prev,defect,_⟩ := fixedW0p r rows g ok
  obtain ⟨be,xe,ze,db,rel⟩ := prev.1
  have ne : e≠0 := g.ne
  obtain ⟨i,rb⟩ : ∃ i, Reduces O (b/e) i := ⟨_,Reduces.self (⟨_,be⟩:O)⟩
  obtain ⟨j,rx⟩ : ∃ j, Reduces O (x/e) j := ⟨_,Reduces.self (⟨_,xe⟩:O)⟩
  change z/e^3∈O at low
  have z2 : Reduces O (z/(e*e)) 0 := by
    have sm := smulW1f g.te low
    rw [show (X h)⁻¹=e from rfl] at sm
    convert sm using 1
    field_simp <;> ring
  have z1 := smulW1f g.te (as_member z2)
  rw [show (X h)⁻¹=e from rfl,show e*(z/(e*e))=z/e by field_simp;ring] at z1
  have m1 := hr (f:=1) O.one_mem one_ne_zero (one_mul e) g.te (i:=i) (j:=j)
    (by rw [mul_one];exact rb) (by rw [mul_one];exact rx)
  rw [mul_one,zero_mul,add_zero] at m1
  have h1 := m1.unique z1
  have zi : i=0 := by linear_combination -1/5760*h1 - (rel i j rb rx)
  subst i
  have mb : b∈intrinsic h := add_mem (mul_mem (pow_mem g.me 2) (pow_mem (intrinsic_jets h 0).1 2))
    (natCast_mem (intrinsic h) 4)
  have gb := gainN1s g mb rb db
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have inv := (Reduces.one O).div eight (by norm_num)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using g.co.specialize (3:ℂ)
  have gains : GainsN1s h O := by
    refine ⟨rb,gb,?_,?_⟩
    · change (b+8*x)/e^2∈O at ze
      change b/e^2∈O at gb
      change x/e^2∈O
      convert O.toSubring.mul_mem (as_member inv) (O.toSubring.sub_mem ze gb) using 1
      ring
    · change (8*δ (V76 h)-3*(b/e)*V76 h)/e∈O at defect
      change b/e^2∈O at gb
      change δ (V76 h)/e∈O
      convert O.toSubring.mul_mem (as_member inv) (O.toSubring.add_mem defect
        (O.toSubring.mul_mem (O.toSubring.mul_mem (as_member three) gb) mv)) using 1
      ring
  refine ⟨gains,?_⟩
  obtain ⟨l,rl⟩ : ∃ l, Reduces O (b/(e*e)) l :=
    ⟨_,Reduces.self (⟨_,by rw [←sq];exact gb⟩:O)⟩
  obtain ⟨p,rp⟩ : ∃ p, Reduces O (x/(e*e)) p :=
    ⟨_,Reduces.self (⟨_,by rw [←sq];exact gains.2.2.1⟩:O)⟩
  have h2 := (hr (as_member g.te) ne (mul_one e) (Reduces.one O) rl rp).unique z2
  rw [←sq] at rl rp
  have sb := smulW1f g.te (as_member rb)
  rw [show (X h)⁻¹=e from rfl,mul_div_cancel₀ _ ne] at sb
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have dx := (eight.sub (two.mul sb)).mul rp
  rw [←mul_div_assoc, mul_zero,sub_zero] at dx
  have lb := scaledN1q g (pow_mem g.me 2) (pow_ne_zero 2 ne) (ratesN1q g).2 mb rl
  rw [(clockN1q g).1] at lb
  have slope := lb.unique dx
  linear_combination -1/9216*h2 + 5/8*slope

end PackT
end QSR.Integration.Ord.AxisField.Lower
