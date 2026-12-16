import Jets2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {w v t p c q e Q f j : ResidueField O}

theorem sign2g (a : ℂ) (null : (putConstant co a)^2+(t*v)^2=0) :
    ∃ s : ℂ, s^2 = -4*a^2 ∧ putConstant co s = -2*(t*v) := by
  let s := 2*Complex.I*a
  have sq : s^2 = -4*a^2 := by unfold s; rw [mul_pow,mul_pow,Complex.I_sq]; ring
  have eq : (putConstant co s)^2=(-2*(t*v))^2 := by
    rw [← map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    linear_combination -4*null
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exact ⟨s,sq,h⟩
  · exact ⟨-s,by rw [neg_sq,sq],by rw [map_neg,h,neg_neg]⟩

theorem scale2g (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v) (ht : Reduces O (η*k h^2) t)
    {s : ℂ} (sq : s^2 = -4*(m.a:ℂ)^2) (b : Jet2g h O η s p f j)
    {L : K} {l z d G I : ResidueField O} (hl : Reduces O L l) (hz : Reduces O (L*z2g h s) z)
    (h1 : Reduces O (L*η*δ (z2g h s)) d) (h2 : Reduces O (L*η^2*δ (δ (z2g h s))) G)
    (h3 : Reduces O (L*η^3*δ (δ (δ (z2g h s)))) I) :
    let a := putConstant co (m.a:ℂ)
    let S := putConstant co s
    respP2g a S t p f l z d G = 0 ∧ respH2g a S t p f j l z d G I = 0 := by
  have sa : (algebraMap ℂ K s)^2 = -4*(realInclusion m.a)^2 := by
    rw [← map_pow,sq,map_mul,map_neg,map_ofNat,map_pow];rfl
  have ss : (putConstant co s)^2 = -4*(putConstant co (m.a:ℂ))^2 := by
    rw [← map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have hp := transferP2g sa ss ha (co.specialize s) hw b.x0 ht b.u0 b.u1 b.u2 b.z0 b.z1 hl hz h1 h2
  have hh := transferH2g ss ha (co.specialize s) hw ht b.u0 b.u1 b.u2 b.u3 b.z0 b.z1 b.z2 hl hz h1 h2 h3
  obtain ⟨pp,hq⟩ := rows2g h r rows co st g (as_member hw) (as_member hu) (as_member ht) s
  exact ⟨(hp.unique (hl.mul pp)).trans (mul_zero _),(hh.unique (hl.mul hq)).trans (mul_zero _)⟩

theorem nonsmall2g (r : Remaining) (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) {s : ℂ} (sq : s^2 = -4*(m.a:ℂ)^2)
    (sg : putConstant co s = -2*(t*v)) (b : Jet2g h O (X h)⁻¹ s p (q+2*p^2) j) :
    z2g h s ≠ 0 ∧ (z2g h s)⁻¹ ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ns : putConstant co s ≠ 0 := by
    rw [sg]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have bad : ¬ Reduces O (z2g h s) 0 := by
    intro hz
    have hz0 : Reduces O (1*z2g h s) 0 := by rwa [one_mul]
    have z1 := Rate73.small g b.zmem hz0
    have z2 := Rate73.small g (intrinsic_stable h _ b.zmem) z1
    rw [mul_assoc 1,← pow_two] at z2
    have z3 := Rate73.small g (intrinsic_stable h _ (intrinsic_stable h _ b.zmem)) z2
    rw [mul_assoc 1,← pow_succ] at z3
    obtain ⟨pp,hh⟩ := scale2g r rows co st g hw hu face.speed sq b (Reduces.one O) hz0 z1 z2 z3
    have np : 2*(putConstant co (m.a:ℂ))^2*t ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 na)) face.nt
    have p0 : p=0 := by
      unfold respP2g at pp
      apply (mul_eq_zero.mp (show 2*(putConstant co (m.a:ℂ))^2*t*p=0 by linear_combination pp)).resolve_left np
    have q0 := face.dp.zero g p0
    unfold respH2g at hh
    rw [p0,q0] at hh
    apply mul_ne_zero (mul_ne_zero np ns) (by norm_num : (8:ResidueField O) ≠ 0)
    linear_combination hh
  constructor
  · intro z; apply bad;rw [z];exact Reduces.zero O
  by_contra pole
  obtain ⟨e,one,_,sm⟩ := pole_inverse pole
  have val := eq_inv_of_mul_eq_one_left one
  rw [inv_inv] at val
  exact bad ⟨e,val,sm⟩

end QSR.Integration.Ord.AxisField.Lower
