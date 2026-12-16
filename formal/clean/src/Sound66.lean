import Project66
import Raw66

/-! Both surviving numerator layers are evaluated with the original denominator.
Only a unit of the valuation ring is cancelled in the reduction. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F} {ε e s : F}
  {σ : ℕ → F} {ρ : ℕ → ResidueField O} {t : ResidueField O} {n b d : ℕ}
  [CharZero (ResidueField O)] {x : F} {p : Pack.Data} {f g : Form66}

theorem test66_spec (st : Reduces O s 0) (ns : s ≠ 0) (he : Reduces O ε 0)
    (ht : Reduces O (e/s) t) (atp : Scaled66 O ε e s σ ρ) (lim : n < 99) (dl : d ≤ 1)
    (basisRed : Reduces O (Pack.basis σ) (Pack.basis ρ)) (nz : Pack.basis ρ ≠ 0)
    (val : Correct σ x p) (test : test66 n b d p f g = true) :
    Reduces O ((ε^n * e^b * x)/s^d) (f.eval ρ + t*g.eval ρ) := by
  simp only [test66,Bool.and_eq_true] at test
  obtain ⟨⟨⟨ok,valid⟩,left⟩,right⟩ := test
  obtain ⟨np,cap,eq⟩ := val ok
  have num := reduce_raw66 st ns he ht atp lim dl valid
  rw [eq,same66_spec cap np nz ok left,same66_spec cap np nz ok right] at num
  have sc : Reduces O (p.s:F) (p.s:ResidueField O) :=
    ⟨(p.s:O),map_natCast O.subtype p.s,map_natCast _ _⟩
  have den := sc.mul (basisRed.pow p.d)
  have nv : (p.s:ResidueField O)*Pack.basis ρ^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr np) (pow_ne_zero _ nz)
  have red := num.div den nv
  rw [show ε^n * e^b * (x * (p.s:F) * Pack.basis σ^p.d) / s^d =
        (ε^n * e^b * x / s^d) * ((p.s:F) * Pack.basis σ^p.d) by ring,
      show f.eval ρ * (p.s:ResidueField O) * Pack.basis ρ^p.d +
          t * (g.eval ρ * (p.s:ResidueField O) * Pack.basis ρ^p.d) =
        (f.eval ρ + t*g.eval ρ) * ((p.s:ResidueField O) * Pack.basis ρ^p.d) by ring,
      mul_div_cancel_right₀ _ (den.nonzero nv),mul_div_cancel_right₀ _ nv] at red
  exact red

end QSR.Integration.Ord.AxisField.Fast
