import Jets0ac
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}

theorem shear_upper (g : Place h O e ν) :
    Reduces O (e^2*torque h/(k h)^2) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have dw := jetW1i h g.still g.me g.ne (low (first_coords h).2.1)
    (show Reduces O (e*δ e/e) (-(1:ResidueField O)) by rw [mul_div_cancel_left₀ _ g.ne];exact g.de)
    g.hw
  have cq : q68 h ∈ O := O.toSubring.mul_mem (g.co _) (g.co _)
  have pq := smulW1f (by simpa using g.te.pow 2 : Reduces O (e^2) 0) cq
  have top := (dw.add pq).add (g.hw.pow 2)
  rw [one_mul,add_zero,neg_sq,one_pow,neg_add_cancel] at top
  have ra := g.co.specialize (m.a:ℂ)
  have rl := g.co.specialize (m.lam:ℂ)
  have ml := (ra.mul rl).mul (g.te.mul g.se)
  have ma := (ra.pow 2).mul (g.se.pow 2)
  have c := (ml.sub ma).sub top
  simp only [mul_zero,zero_pow (by decide : 2≠0),sub_zero] at c
  have id : 2*realInclusion m.a*(e^2*torque h/(k h)^2) =
    (realInclusion m.a*realInclusion m.lam*(e*(e*(k h)⁻¹^2))
     -(realInclusion m.a)^2*(e*(k h)⁻¹^2)^2)-
       ((e*e*δ (W h)+e^2*q68 h)+(e*W h)^2) := by
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    have l : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
        2*(realInclusion m.a*torque h/k h^2) := shear_law h
    field_simp at l ⊢
    linear_combination e^2*l
  erw [←id] at c
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nn := mul_ne_zero two_ne_zero na
  have endp := c.div (two.mul ra) nn
  erw [zero_div,mul_div_cancel_left₀ _ ((two.mul ra).nonzero nn)] at endp
  exact endp

theorem large (g : Place h O e ν) (out : e*torque h∉O) :
    let t := (e*torque h)⁻¹
    let z := e^2*torque h/k h^2
    t≠0 ∧ z≠0 ∧ Reduces O t 0 ∧ Reduces O z 0 ∧
    (k h)^2*z*t=e ∧
    ∃ a : ℚ, 0<a ∧ ReadAt h O e (e*t) (torque h) ((a:ResidueField O)+1) 1 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  intro t z
  have ne := g.ne
  have n : e*torque h≠0 := fun f => out (f.symm ▸ O.zero_mem)
  have nv := right_ne_zero_of_mul n
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nt := inv_ne_zero n
  have mt : t∈intrinsic h := inv_mem (mul_mem g.me (torsion_mem h))
  have st : Reduces O t 0 := (Time0s.small_iff nt).mpr (by rw [inv_inv]; exact out)
  refine ⟨nt,div_ne_zero (mul_ne_zero (pow_ne_zero _ ne) nv) (pow_ne_zero _ nk),st,shear_upper g,?_,?_⟩
  · unfold z t;field_simp;ring
  obtain ⟨d,rd⟩ : ∃ d, Reduces O (e*δ t/t) d := ⟨_,Reduces.self (⟨_,g.lg _ mt⟩:O)⟩
  obtain ⟨a,ha,ea⟩ := g.strict _ mt nt st d rd
  refine ⟨a,ha,mul_mem g.me mt,mul_ne_zero ne nt,torsion_mem h,?_,?_⟩
  · convert rd.add g.de using 1
    · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      have nt : t≠0 := nt
      field_simp
      ring
    · rw [←ea];ring
  · rw [show e*t*torque h=1 by unfold t;field_simp]
    exact Reduces.one O

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
