import Sparse59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

variable {O : ValuationSubring K} {ε : K} {e : O} {m n b s t : ℕ} {x y : K}
variable {σ : ℕ → K} {l : ℕ}
theorem data_band (lo : ConstantsIn O) (he : ε ∈ O) (base : Basis59 O ε e σ l m)
    {u : ResidueField O} (unit : Reduces O (Pack.basis σ) u) (nz : u ≠ 0)
    {p : Pack.Data} (val : Pack.Correct σ x p) (test : check59 l n b p = true)
    (lim : n < 99) : Band O ε e m n b x := by
  letI : CharZero (ResidueField O) := lo.characteristic
  obtain ⟨yes,ok⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨ns,_,eq⟩ := val yes
  have num := raw_band lo he base ok lim
  have k : Band O ε e m 0 0 (σ 0) := base 0 (by decide) (by simp [degree59,order56])
  have a : Band O ε e m 0 0 (σ 2) := base 2 (by decide) (by simp [degree59,order56])
  have unitb : Band O ε e m 0 0 (Pack.basis σ) := k.mul a
  have sc : Band O ε e m 0 0 (p.s:K) := by
    simpa only [map_natCast] using Band.scalar O ε e m lo (p.s:ℂ)
  have sn : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using lo.specialize (p.s:ℂ)
  have den := sn.mul (unit.pow p.d)
  have nden : (p.s:ResidueField O) * u^p.d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ns) (pow_ne_zero _ nz)
  have bden : Band O ε e m 0 0 ((p.s:K)*Pack.basis σ^p.d) := by
    simpa only [Nat.zero_mul,Nat.zero_add] using sc.mul (unitb.pow lo p.d)
  have z := num.mul (bden.inv (as_member (den.inv nden)))
  rw [eq,mul_assoc x,mul_inv_cancel_right₀ (den.nonzero nden)] at z
  exact z

theorem band_code {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
    (h : Ready u mark) (r : Remaining) (p : FirstCenter h O)
    (base : Basis59 O ((δ (k h))⁻¹) e (symbol55 h r) l m)
    (t : Term55) (test : check59 l n b (runCode t) = true) (lim : n < 99) :
    Band O ((δ (k h))⁻¹) e m n b (read55 h r t) := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (1*putConstant p.base (mark.a:ℂ)) :=
    p.curv.mul (p.base.specialize (mark.a:ℂ))
  have nz : 1*putConstant p.base (mark.a:ℂ) ≠ 0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr mark.a_ne))
  exact data_band p.base (as_member p.small) base u nz (runCode_spec h r t) test lim

end QSR.Integration.Ord.AxisField.Fast
