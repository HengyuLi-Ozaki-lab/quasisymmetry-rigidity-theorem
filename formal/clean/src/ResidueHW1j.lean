import FormsHW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
theorem residueHW1j {O : ValuationSubring K} {σ : ℕ → K} {a A R z : ResidueField O}
    (co : ConstantsIn O) (side : Side138 O σ)
    (test : check138 2 0 gapHW1j = true) (zero : polyHW1j.eval σ = 0)
    (ra : Reduces O (σ 2) a) (na : a ≠ 0) (rA : Reduces O (AHW1j.eval σ) A)
    (pos : PosIW1i R)
    (rE : Reduces O (σ 10) R) (rF : Reduces O (σ 11) (2*R^2))
    (rG : Reduces O (σ 12) (6*R^3))
    (rZ : Reduces O (σ 22) z)
    (rT : Reduces O (σ 23) ((2-R)*z))
    (rQ : Reduces O (σ 24) (2*(2-R)*z))
    (rN : Reduces O (σ 25) (2*(2-R)*(2+R)*z)) :
    8*z*(R-1)*(R+4)=A*(R-4) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have e := side.sound test
  unfold Tiny134 gapHW1j at e
  rw [subHW1j_eval,mul_evalHW1j,powHW1j_eval,atom_evalHW1j,zero,pow_zero,mul_one,
    zero_sub,neg_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 side.ng)] at e
  have ef := e.neg
  rw [neg_neg,neg_zero,frontHW1j_eval] at ef
  have r2 := coef136 co 2
  have r6 := coef136 co 6
  have r8 := coef136 co 8
  have r12 := coef136 co 12
  have r48 := coef136 co 48
  norm_num at r2 r6 r8 r12 r48
  have z1 := (((r2.mul (rE.pow 2)).add (r2.mul rF)).add rG).mul rZ
  have z2 := (rF.sub (r2.mul rE)).mul rT
  have term := (((z1.add z2).sub ((rE.add r2).mul rQ)).sub rN)
  have first := (r48.mul (ra.pow 2)).mul term
  have last := ((r12.mul rA).mul (ra.pow 2)).mul (((r6.mul rE).sub rF).add r8)
  have eq := (first.add last).unique ef
  have fact : 24*a^2*(R+1)*(8*z*(R-1)*(R+4)-A*(R-4)) = 0 := by
    linear_combination eq
  have nr : R+1 ≠ 0 := by
    obtain ⟨u,hu,ru⟩ := pos
    rw [ru]
    have nu : u+1≠0 := by positivity
    simpa only [Rat.cast_add,Rat.cast_one] using
      (Rat.cast_ne_zero.mpr nu : ((u+1:ℚ):ResidueField O)≠0)
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp fact).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nr)

end QSR.Integration.Ord.AxisField.Lower
