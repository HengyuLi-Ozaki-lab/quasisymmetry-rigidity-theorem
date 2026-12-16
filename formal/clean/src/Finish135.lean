import Top135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ t y z s : K}
    {σ : ℕ → K} {d α β : ResidueField O}

private theorem scaled135 {X Q : K} (nt : t ≠ 0) (mt : t ∈ O) (ix : X*y^2 ∈ O)
    (q : Tiny134 O (t^3*s/y) Q) : Tiny134 O (t*s/y^3) (X*Q) := by
  have a := q.mul (O.toSubring.mul_mem (O.pow_mem mt 2) ix)
  unfold Tiny134 at *
  rw [div_div_eq_mul_div,show t^2*(X*y^2)*Q*y=t^2*(X*Q*y^3) by ring,
    pow_succ t 2,mul_assoc (t^2) t s,mul_div_mul_left _ _ (pow_ne_zero 2 nt)] at a
  rwa [div_div_eq_mul_div]

theorem finish135 (co : ConstantsIn O) (tan : Tangent69 h O η) (nd : d ≠ 0)
    (scale : Reduces O (η/ρ) d) (mi : ∀ j, σ j ∈ intrinsic h)
    (c : Side135 O σ t y z s)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (rv : Reduces O (y*σ 14) (-2)) (rx : Reduces O (y/s) α) (rz : Reduces O (z/s) β)
    (unit : α=1 ∨ β=1) (hp : Tiny134 O (t^3*s/y) (rowP131.eval σ))
    (ss : Tiny134 O (t^3*s/y) (rowS131.eval σ))
    (cc : Tiny134 O (t*s/y^3) (H135.eval σ)) : False := by
  have init := c.sound testI135
  change Tiny134 O (t^0*s/y^3) (H135.eval σ + ((-1:ℤ):K)*init135.eval σ) at init
  rw [pow_zero,one_mul,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at init
  have dc := cc.rate tan nd scale (intrinsic131 h mi H135)
  rw [diff_spec131 law H135 (by decide +kernel)] at dc
  have mt := as_member c.st
  rw [mul_div_assoc] at cc
  have u := (cc.drop mt c.nt).sub init
  rw [sub_sub_cancel] at u
  have tx := c.sound testX135
  change Reduces O (tx135.eval σ / (t^0/y^2)) 0 at tx
  rw [pow_zero,div_div_eq_mul_div,div_one] at tx
  have q := (hp.mul (intCast_mem O.toSubring (2:ℤ))).add (ss.mul (intCast_mem O.toSubring (-1:ℤ)))
  have p := scaled135 c.nt mt (as_member tx) q
  have w := (dc.mul (intCast_mem O.toSubring (2:ℤ))).add (p.mul (intCast_mem O.toSubring (-1:ℤ)))
  rw [← mul_assoc ((-1:ℤ):K) (tx135.eval σ)] at w
  change Tiny134 O (t*s/y^3) (Z135.eval σ) at w
  have last := c.sound testL135
  change Tiny134 O (t^1*s/y^3) (Z135.eval σ + ((-1:ℤ):K)*last135.eval σ) at last
  rw [pow_one,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at last
  have v := w.sub last
  rw [sub_sub_cancel] at v
  exact leading135 co c.nt c.ny c.gt c.xy c.zy rv rx rz unit u v

end QSR.Integration.Ord.AxisField.Lower
