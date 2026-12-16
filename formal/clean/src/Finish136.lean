import End136
import Cubic136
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

theorem finish136 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Side136 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (rx : Reduces O (σ 12) (-1/2))
    (hp : Tiny134 O (σ 1^3*σ 13^2) (rowP131.eval σ))
    (hm : Tiny134 O (σ 1^3*σ 13^2) (rowM131.eval σ))
    (hn : Tiny134 O (σ 1^3*σ 13^2) (rowN131.eval σ)) : False := by
  obtain ⟨hb,ss⟩ := cubic136 h co tan nd scale mi c ra na law hp hm hn
  obtain ⟨hx,hv,hu⟩ := tangent136 co c rx hp ss hb
  have k := refine136 co c hb hx hv hu
  have dk := k.rate tan nd scale (intrinsic131 h mi K136)
  rw [diff_spec131 law K136 goodK136] at dk
  have mem := c.mem
  have tx := member131 mem kx136
  have mid : Tiny134 O (σ 1*σ 13^2) (inner136.eval σ) :=
    (dk.mul (intCast_mem O.toSubring (2:ℤ))).add
      (((hp.relax (mem 1) c.ng).mul (O.mul_mem _ _ (intCast_mem O.toSubring (-2:ℤ)) tx)).add
      (k.mul (O.mul_mem _ _ (O.mul_mem _ _ (intCast_mem O.toSubring (-1:ℤ)) (mem 1)) (member131 mem dx136))))
  have top : Tiny134 O (σ 1*σ 13^2) (fin136.eval σ) :=
    (mid.mul (member131 mem left134)).add ((ss.relax (mem 1) c.ng).mul tx)
  have e := c.sound testClose136
  rw [pow_one] at e
  exact obstruction136 co c rx hx hv (move136 top e)

end QSR.Integration.Ord.AxisField.Lower
