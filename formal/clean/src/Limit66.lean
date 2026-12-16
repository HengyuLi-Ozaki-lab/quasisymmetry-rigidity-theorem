import Null66
import Sound66
import Equations66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))


include p in
theorem row_limit66 {s : K} {y : Fin 10 → ResidueField O} {ρ : ℕ → ResidueField O}
    (u1 : c.U = 1) (dir : Direction66 O (coords66 h c) s y)
    (atp : Scaled66 O ((δ (k h))⁻¹) (c.e:K) s (symbol55 h r) ρ)
    (z : ρ 0 = 1) (aa : ρ 2 = putConstant p.base (m.a:ℂ))
    (R : Row66) (lim : R.n < 99) (hn : 4 ≤ R.n) (hb : 2 ≤ R.b)
    (C : read55 h r R.C ∈ O)
    (low : ((δ (k h))⁻¹)^(R.n-1)*(c.e:K)^(R.b-1)*read55 h r R.F ∈ O)
    (test : R.check = true) : R.limit ρ y := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  let ε := (δ (k h))⁻¹
  have bs : Reduces O (Pack.basis (symbol55 h r)) (Pack.basis ρ) := by
    rw [Pack.basis,Pack.basis,z,aa]
    exact p.curv.mul (p.base.specialize (m.a:ℂ))
  have nz : Pack.basis ρ ≠ 0 := by
    rw [Pack.basis,z,aa,one_mul]
    exact (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have le : R.n-4 < 99 := by omega
  have ht : Reduces O ((c.e:K)/s) (y 9) := dir.2.2.1 9
  have dz : Reduces O (ε^4*(c.e:K)^2*read55 h r null66/s) (y 0) := by
    rw [null_field66 h r c u1]
    exact dir.2.2.1 0
  obtain ⟨rt,qt⟩ := Bool.and_eq_true_iff.mp test
  have r1 := test66_spec dir.2.1 dir.1 p.small ht atp lim (by decide : 1 ≤ 1)
    bs nz (runCode_spec h r R.residual) rt
  have q1 := test66_spec dir.2.1 dir.1 p.small ht atp le (by decide : 0 ≤ 1)
    bs nz (runCode_spec h r R.Q) qt
  rw [pow_one] at r1
  rw [pow_zero,div_one,Form66.readLit,Int.cast_zero,mul_zero,add_zero] at q1
  have out := r1.add (q1.mul dz)
  change Reduces O (ε^R.n*(c.e:K)^R.b*(read55 h r R.C*read55 h r R.F-
    read55 h r R.Q*read55 h r null66)/s +
    (ε^(R.n-4)*(c.e:K)^(R.b-2)*read55 h r R.Q)*(ε^4*(c.e:K)^2*read55 h r null66/s)) _ at out
  rw [null_split66 _ _ _ _ _ _ _ hn hb] at out
  exact out.unique (vanishing66 (by omega : 1 ≤ R.n) (by omega : 1 ≤ R.b) p.small ht C low)

end QSR.Integration.Ord.AxisField.Fast
