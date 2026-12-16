import Assembly135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

theorem slope136 {O : ValuationSubring K} (co : ConstantsIn O) {E T G : K}
    (q : Narrow135 O E T G) : G ≠ 0 ∧ Reduces O (T/G) (-1/2) ∧ Reduces O (E/G^2) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨s,t,y,_,ns,_,rt,ry,unit,_,rz,edge⟩ := q
  have ny : y ≠ 0 := by
    intro h
    rw [h,zero_add] at edge
    rcases unit with a|a
    · rw [a] at edge
      norm_num at edge
    · exact one_ne_zero (a.symm.trans h)
  have ng : G ≠ 0 := by
    intro a
    have nz := ry.nonzero ny
    rw [a,zero_div] at nz
    exact nz rfl
  refine ⟨ng,?_,?_⟩
  · have e : t/y = -1/2 := by
      rw [div_eq_iff ny]
      linear_combination (1/2)*edge
    have w := rt.div ry ny
    rw [e] at w
    convert w using 1
    field_simp
  · have w := rz.div (ry.pow 2) (pow_ne_zero _ ny)
    rw [zero_div] at w
    convert w using 1
    field_simp

end QSR.Integration.Ord.AxisField.Lower
