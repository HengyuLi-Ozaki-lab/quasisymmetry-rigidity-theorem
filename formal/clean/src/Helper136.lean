import Mask136
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000
variable {O : ValuationSubring K} {σ : ℕ → K}

variable {a b x y z : K} {α β : ResidueField O}

theorem small136 (c : Side136 O σ) (p : Tiny134 O (σ 1^3*σ 13^2) x) :
    Tiny134 O (σ 13) x := by
  have l := (p.relax (c.mem 1) c.ng).drop (c.mem 1) c.ng
  have e := l.mul (c.mem 13)
  unfold Tiny134 at *
  rwa [pow_two,mul_div_mul_left _ _ c.nz] at e

theorem move136 (p : Tiny134 O z x)
    (q : Tiny134 O z (x+((-1:ℤ):K)*y)) : Tiny134 O z y := by
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at q
  have eq := p.sub q
  rwa [sub_sub_cancel] at eq

theorem residue136 (h : Reduces O y α) (p : Tiny134 O (a^0*b^0) (x+((-1:ℤ):K)*y)) :
    Reduces O x α := by
  unfold Tiny134 at p
  rw [pow_zero,pow_zero,mul_one,div_one,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at p
  simpa only [sub_add_cancel,zero_add] using p.add h

theorem lin136 (p : Tiny134 O z (a*x+y))
    (ra : Reduces O a α) (na : α ≠ 0) (rb : Reduces O (y/z) β) :
    Reduces O (x/z) ((0-β)/α) := by
  unfold Tiny134 at p
  rw [add_div,mul_div_assoc] at p
  have e := (p.sub rb).div ra na
  rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ (ra.nonzero na)] at e

theorem qlift136 (c : Side136 O σ) (a : K) (ha : a ∈ O) :
    Reduces O (σ 1*a) 0 := by
  simpa only [zero_mul] using c.sg.mul (Reduces.self (⟨_,ha⟩ : O))

theorem left136 (c : Side136 O σ) : Reduces O (left134.eval σ) 1 := by
  change Reduces O (((1:ℤ):K) + ((-1:ℤ):K)*(σ 1*σ 14)) 1
  rw [Int.cast_neg,Int.cast_one]
  simpa only [mul_zero,add_zero] using
    (Reduces.one O).add ((Reduces.one O).neg.mul (qlift136 c _ (c.mem 14)))

theorem coef136 (co : ConstantsIn O) (k : ℤ) : Reduces O (k:K) (k:ResidueField O) := by
  simpa only [map_intCast] using co.specialize (k:ℂ)

theorem zero136 (c : Side136 O σ) {p : Form65}
    (ok : check136 0 1 p = true) : Tiny134 O (σ 13) (p.eval σ) := by
  have e := c.sound ok
  rwa [pow_zero,pow_one,one_mul] at e

end QSR.Integration.Ord.AxisField.Lower
