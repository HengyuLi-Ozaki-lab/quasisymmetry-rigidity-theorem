import MatrixAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





variable [CharZero (ResidueField O)] {M : IntermediateField ℂ K}
  {cc w A Bv C L D E nu u0 u1 u2 v0 v1 v2 p0 p1 p2 : ResidueField O}

theorem advance1 (m : Motion M O cc w A Bv C L D E nu u0 u1 u2 v0 v1 v2 p0 p1 p2)
    (eq : line1 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0) : line2 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0 := by
  have i := DiffPair68.num M δ O
  have p := ((((((((i 255).neg).mul m.rcc).sub ((i 568).mul (m.rw.square))).mul m.rA).add ((((i 660).mul m.rcc).add ((i 2548).mul (m.rw.square))).mul m.rBv)).add ((((((i 361).neg).mul m.rcc).mul m.rw).sub ((i 1208).mul (m.rw.cube))).mul m.rC)).add (((((((((((((((i 15).neg).mul m.rcc).mul m.rp1).sub ((((i 30).mul m.rcc).mul m.rp2).mul m.rw)).sub (((i 10).mul m.rp0).mul m.rw)).sub (((i 25).mul m.rp1).mul (m.rw.square))).sub (((i 40).mul m.rp2).mul (m.rw.cube))).add (((i 195).mul m.ru0).mul m.rw)).add (((i 195).mul m.ru1).mul (m.rw.square))).add (((i 195).mul m.ru2).mul (m.rw.cube))).sub (((i 600).mul m.rv0).mul m.rw)).sub (((i 600).mul m.rv1).mul (m.rw.square))).sub (((i 600).mul m.rv2).mul (m.rw.cube))).mul m.rL))
  simp only [Nat.cast_ofNat] at p
  have d := p.vanish m.reg eq
  unfold line1 at eq
  unfold line2
  apply mul_left_cancel₀ (show (3:ResidueField O)≠0 by norm_num)
  linear_combination 45*d + 45*nu*eq - (-255*cc - 568*w^2)*m.d - (660*cc + 2548*w^2)*m.e

end LastAF
end QSR.Integration.Ord.AxisField.Lower
