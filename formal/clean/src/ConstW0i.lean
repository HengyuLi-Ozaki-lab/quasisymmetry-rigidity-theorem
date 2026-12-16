import BoundW0i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 48000000
set_option maxRecDepth 20000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

theorem freeW0i (tr : Transcendental ℂ (k h)) (bound : Bounded0i h) :
    Transcendental ℂ (W h) := by
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {W h})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ (W h)
  rw [eq] at mw
  obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp mw
  have dw : δ (W h)=0 := by rw [←hz,Derivation.map_algebraMap]
  obtain ⟨c,hc⟩ := realConstantW1e dw (realCoords0h h).2
  obtain ⟨O,co,out⟩ := place_over_field ℂ tr
  change ConstantsIn O at co
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨t,e,_,small⟩ := pole_inverse out
  have st : Reduces O (k h)⁻¹ 0 := ⟨t,eq_inv_of_mul_eq_one_left e,small⟩
  let C := c^2+m.a*m.b
  let R := realInclusion
  have cpos : 0 < C := add_pos_of_nonneg_of_pos (sq_nonneg _) m.laws.elliptic
  have w : W h ∈ O := by rw [hc];exact co (c:ℂ)
  have rel : 2*U h = R m.a*R m.lam/k h^2 - (R m.a)^2/k h^4 - R C := by
    dsimp only [C,R]
    rw [map_add,map_pow,map_mul realInclusion m.a m.b]
    have s := shear_law h
    change δ (W h)+realInclusion m.a*realInclusion m.b+W h^2=
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*U h at s
    rw [dw,hc] at s
    linear_combination s
  have ra := co.specialize (m.a:ℂ)
  have rz := co.specialize (m.lam:ℂ)
  have r₁ := (ra.mul rz).mul (st.pow 2)
  have r₂ := (ra.pow 2).mul (st.pow 4)
  have tiny : Reduces O (R m.a*R m.lam/k h^2 - (R m.a)^2/k h^4) 0 := by
    simpa only [inv_pow,← div_eq_mul_inv,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),mul_zero,sub_zero] using r₁.sub r₂
  have hu : Reduces O (2*U h) (-putConstant co (C:ℂ)) := by
    rw [rel]
    simpa only [zero_sub] using tiny.sub (co.specialize (C:ℂ))
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have v := hu.div two two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero] at v
  have impossible := hu.unique (two.mul (bound O co out w (as_member v)))
  rw [mul_zero,neg_eq_zero] at impossible
  exact (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr cpos.ne') impossible

end QSR.Integration.Ord.AxisField.Lower
