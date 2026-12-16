import MainPW1j
import ScaleW1jS
import ExcludeW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {R : ResidueField O}

theorem headPW1j (r : Remaining) (rows : FieldRows h r)
    (g : MovingW1i h O η R) (co : ConstantsIn O) {C : ℂ}
    (sq : C^2 = -4*(m.a:ℂ)^2)
    (mL : offsetW1j h C∈intrinsic h) (tiny : Reduces O (η*offsetW1j h C) 0) :
    ∃ z, Reduces O (offsetW1j h C/(η*k h^2)) z ∧ 8*z=putConstant co C := by
  letI : CharZero (ResidueField O) := co.characteristic
  let L := offsetW1j h C
  let s := η*k h^2
  have rel : (putConstant co C)^2 = -4*(putConstant co (m.a:ℂ))^2 := by
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nc : putConstant co C≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0)] at rel
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ na) rel.symm
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns : s ≠ 0 := mul_ne_zero g.ne (pow_ne_zero 2 nk)
  have t : Reduces O (η*s⁻¹) 0 := by
    have en := g.ne
    rw [show η*s⁻¹=((k h)⁻¹)^2 by dsimp [s]; field_simp]
    simpa only [zero_pow (by decide : 2≠0)] using g.st.pow 2
  have iz : L/s ∈ O := by
    by_contra b
    obtain ⟨y,_,d,f,n⟩ := largeW1jS g mL b
    have nl : L≠0 := by intro h0;rw [h0,zero_div] at b;exact b O.zero_mem
    obtain ⟨u,one,_,sm⟩ := pole_inverse b
    have e := eq_inv_of_mul_eq_one_left one
    rw [inv_div,div_eq_inv_mul] at e
    have D : Reduces O (L⁻¹*s) 0 := ⟨u,e,sm⟩
    have p := smulW1f t (as_member D)
    rw [show η*s⁻¹*(L⁻¹*s)=η*L⁻¹ by field_simp] at p
    have z : Reduces O (L⁻¹*L) 1 := by rw [inv_mul_cancel₀ nl];exact Reduces.one O
    rw [div_eq_inv_mul] at d f
    exact largePW1j nc n (mainPW1j r rows g co sq mL tiny p z d f D)
  obtain ⟨z,hz⟩ : ∃ z, Reduces O (L/s) z := ⟨_,Reduces.self (⟨_,iz⟩:O)⟩
  obtain ⟨d,f,_⟩ := smallW1jS g mL hz
  refine ⟨z,hz,?_⟩
  rw [div_eq_inv_mul] at hz d f
  have D : Reduces O (s⁻¹*s) 1 := by rw [inv_mul_cancel₀ ns];exact Reduces.one O
  exact smallPW1j g.pos nc rel (mainPW1j r rows g co sq mL tiny t hz d f D)

end QSR.Integration.Ord.AxisField.Lower
