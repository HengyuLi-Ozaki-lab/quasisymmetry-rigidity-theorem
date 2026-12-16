import Cubic134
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

theorem scalar_zero134 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Center134 O σ s)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (hp : Tiny134 O (σ 1^3*s) (rowP131.eval σ))
    (hm : Tiny134 O (σ 1^3*s) (rowM131.eval σ))
    (hn : Tiny134 O (σ 1^3*s) (rowN131.eval σ)) :
    Tiny134 O s (c134.eval σ) ∧ Tiny134 O s (scalar134.eval σ) := by
  obtain ⟨cc,ss⟩ := cubic134 h co tan nd scale mi c ra na law hp hm hn
  refine ⟨cc.drop (c.mem 1) c.ng,?_⟩
  have dc := cc.rate tan nd scale (intrinsic131 h mi c134)
  rw [diff_spec131 law c134 (by decide +kernel)] at dc
  have left : Reduces O (left134.eval σ) 1 := by
    change Reduces O (((1:ℤ):K) + ((-1:ℤ):K)*(σ 1*σ 14)) 1
    rw [Int.cast_neg,Int.cast_one]
    simpa only [zero_mul,mul_zero,add_zero] using
      (Reduces.one O).add ((Reduces.one O).neg.mul (c.sg.mul (Reduces.self (⟨_,c.mem 14⟩ : O))))
  have eq := c.sound checkC134
  change Tiny134 O (σ 1^1*s) (left134.eval σ * (((2:ℤ):K)*(diff131 drive131 c134).eval σ +
    (((-1:ℤ):K)*(σ 1*scalar134.eval σ) + (((-2:ℤ):K)*right134.eval σ)*rowP131.eval σ)) +
    right134.eval σ * rowS131.eval σ) at eq
  rw [pow_one] at eq
  have e := eq.sub (ss.mul (member131 c.mem right134))
  rw [add_sub_cancel_right] at e
  have f := (e.cancel left one_ne_zero).sub (dc.mul (intCast_mem O.toSubring (2:ℤ)))
  rw [add_sub_cancel_left] at f
  have g := f.sub ((hp.relax (c.mem 1) c.ng).mul
    (O.mul_mem _ _ (intCast_mem O.toSubring (-2:ℤ)) (member131 c.mem right134)))
  rw [add_sub_cancel_right,Int.cast_neg,Int.cast_one] at g
  have j := g.cancel (Reduces.one O).neg (neg_ne_zero.mpr one_ne_zero)
  unfold Tiny134 at *
  rwa [mul_div_mul_left _ _ c.ng] at j

end QSR.Integration.Ord.AxisField.Lower
