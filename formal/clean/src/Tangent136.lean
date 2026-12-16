import Helper136
import Check136
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000
variable {O : ValuationSubring K} {σ : ℕ → K}

theorem param136 (co : ConstantsIn O) (c : Side136 O σ) :
    Reduces O (q136.eval σ) 2 := by
  change Reduces O (((2:ℤ):K)+σ 1*qp136.eval σ) 2
  have r := (coef136 co 2).add (qlift136 c _ (member131 c.mem qp136))
  simpa using r

theorem tangent136 (co : ConstantsIn O) (c : Side136 O σ)
    (rx : Reduces O (σ 12) (-1/2))
    (hp : Tiny134 O (σ 1^3*σ 13^2) (rowP131.eval σ))
    (ss : Tiny134 O (σ 1^3*σ 13^2) (rowS131.eval σ))
    (hb : Tiny134 O (σ 1*σ 13^2) (packB136.eval σ)) :
    Reduces O (X136.eval σ/σ 13) (-10) ∧ Reduces O (σ 14/σ 13) 10 ∧
      Reduces O (σ 15/σ 13) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have h : Tiny134 O (σ 13) (packB136.eval σ) := by
    have t := (hb.drop (c.mem 1) c.ng).mul (c.mem 13)
    unfold Tiny134 at *
    rwa [pow_two,mul_div_mul_left _ _ c.nz] at t
  have k : Tiny134 O (σ 13)
      ((((12:ℤ):K)*q136.eval σ*σ 12)*X136.eval σ +
      (((24:ℤ):K)*(((11:ℤ):K)+((32:ℤ):K)*σ 12))*σ 13) :=
    move136 h (zero136 c testCoarse136)
  have a := ((coef136 co 12).mul (param136 co c)).mul rx
  have b := (coef136 co 24).mul ((coef136 co 11).add ((coef136 co 32).mul rx))
  have x₀ : Reduces O (X136.eval σ/σ 13) (-10) := by
    have e := lin136 k a (by norm_num) (β:=((24:ℤ):ResidueField O)*(((11:ℤ):ResidueField O)+((32:ℤ):ResidueField O)*(-1/2))) (by rw [mul_div_cancel_right₀ _ c.nz]; exact b)
    convert e using 1
    norm_num
  have t : Tiny134 O (σ 13) (left134.eval σ *
      (((((2:ℤ):K)+σ 1*σ 12)*X136.eval σ)+((2:ℤ):K)*σ 14)) :=
    move136 (small136 c ss) (zero136 c testS136)
  have q := t.cancel (left136 c) one_ne_zero
  rw [add_comm] at q
  have v₀ : Reduces O (σ 14/σ 13) 10 := by
    have e := lin136 q (β:=(((2:ℤ):ResidueField O)+0)*(-10)) (coef136 co 2) (by norm_num)
      (by rw [mul_div_assoc];exact ((coef136 co 2).add (qlift136 c _ (c.mem 12))).mul x₀)
    convert e using 1
    norm_num
  have p : Tiny134 O (σ 13) (σ 15 + (σ 14 + X136.eval σ)) :=
    move136 (small136 c hp) (zero136 c testP0_136)
  unfold Tiny134 at p
  rw [add_div,add_div] at p
  have u := p.sub (v₀.add x₀)
  rw [add_sub_cancel_right] at u
  refine ⟨x₀,v₀,?_⟩
  simpa using u

end QSR.Integration.Ord.AxisField.Lower
