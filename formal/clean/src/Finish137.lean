import Cubic137
import Error137
import Pol137
import Coef137
import Root137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ s : K}
    {σ : ℕ → K} {aa d : ResidueField O}

theorem finish137 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Side137 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (rx : Reduces O (σ 12) (-1/2))
    {r : ResidueField O} (rg : Reduces O (σ 1) r) (nr : r ≠ 0)
    (hx : Reduces O (X136.eval σ / σ 13) (-(r^2+8*r+20)/2))
    (hv : Reduces O (σ 14/σ 13) (2*r+10))
    (hu : Reduces O (σ 15/σ 13) (3*r))
    (hp : Tiny134 O (σ 13^2) (rowP131.eval σ))
    (hm : Tiny134 O (σ 13^2) (rowM131.eval σ))
    (hn : Tiny134 O (σ 13^2) (rowN131.eval σ)) : r = -2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have rv := hv.mul c.sz
  rw [div_mul_cancel₀ _ c.nz,mul_zero] at rv
  obtain ⟨q,dg⟩ := coeff137 co c rg rx rv
  obtain ⟨base,ss⟩ := cubic137 h co tan nd scale mi c ra na law hp hm hn
  have b := move136 (y:=(((6:ℤ):K)*(σ 1*σ 1)*q136.eval σ)*j137.eval σ + be137.eval σ)
    base (c.sound testsecond137)
  have be : Tiny134 O (σ 13^2) (be137.eval σ) :=
    err_small137 co c rg hx hv hu g4137 bx136 bv136 bu136 bX137 bV137 bU137
  have j0 := b.sub be
  rw [add_sub_cancel_right] at j0
  have k := j0.cancel (((coef136 co 6).mul (rg.mul rg)).mul q)
    (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero nr nr)) (by norm_num))
  have dk := k.rate tan nd scale (intrinsic131 h mi j137)
  rw [diff_spec131 law j137 goodJ137] at dk
  have mem := c.mem
  have tx := member131 mem kx136
  have mid : Tiny134 O (σ 13^2) (inner137.eval σ) :=
    (dk.mul (intCast_mem O.toSubring (2:ℤ))).add
      (((hp).mul (O.mul_mem _ _ (intCast_mem O.toSubring (-2:ℤ)) tx)).add
      (k.mul (O.mul_mem _ _ (O.mul_mem _ _ (intCast_mem O.toSubring (-1:ℤ)) (mem 1)) (member131 mem dx136))))
  have top : Tiny134 O (σ 13^2) (fin137.eval σ) :=
    (mid.mul (member131 mem left134)).add ((ss).mul tx)
  have e := move136 (y:=te137.eval σ + ((-4:ℤ):K)*(σ 13*σ 13*pol137.eval σ))
    (top.mul (intCast_mem O.toSubring (2:ℤ))) (c.sound testClose137)
  have te : Tiny134 O (σ 13^2) (te137.eval σ) :=
    err_small137 co c rg hx hv hu (.atom 1) rx136 rv136 (.lit 0) tX137 tV137 tU137
  have aux := e.sub te
  rw [add_sub_cancel_left] at aux
  rw [← law 1 (by decide)] at dg
  exact root137 h co tan nd scale (mi 1) rg nr dg (pol_zero137 co c rg aux)

end QSR.Integration.Ord.AxisField.Lower
