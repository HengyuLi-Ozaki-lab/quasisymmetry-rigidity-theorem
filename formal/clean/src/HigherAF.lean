import RiseAF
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

theorem advance2 (m : Motion M O cc w A Bv C L D E nu u0 u1 u2 v0 v1 v2 p0 p1 p2)
    (eq : line2 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0) : line3 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0 := by
  have i := DiffPair68.num M δ O
  have h4 := m.rw.square.square
  rw [←pow_mul,show (2:ℕ)*2=4 by decide] at h4
  have p := ((((((((i 23475).mul m.rcc).mul m.rw).add ((i 40096).mul (m.rw.cube))).mul m.rA).add ((((((i 111900).neg).mul m.rcc).mul m.rw).sub ((i 180316).mul (m.rw.cube))).mul m.rBv)).add (((((i 720).mul (m.rcc.square)).add (((i 54877).mul m.rcc).mul (m.rw.square))).add ((i 84416).mul h4)).mul m.rC)).add ((((((((((((((((((((((i 450).mul (m.rcc.square)).mul m.rp2).add (((i 150).mul m.rcc).mul m.rp0)).add ((((i 900).mul m.rcc).mul m.rp1).mul m.rw)).add ((((i 2550).mul m.rcc).mul m.rp2).mul (m.rw.square))).sub (((i 6750).mul m.rcc).mul m.ru0)).sub ((((i 9675).mul m.rcc).mul m.ru1).mul m.rw)).sub ((((i 12600).mul m.rcc).mul m.ru2).mul (m.rw.square))).add (((i 18900).mul m.rcc).mul m.rv0)).add ((((i 27900).mul m.rcc).mul m.rv1).mul m.rw)).add ((((i 36900).mul m.rcc).mul m.rv2).mul (m.rw.square))).add (((i 250).mul m.rp0).mul (m.rw.square))).add (((i 1000).mul m.rp1).mul (m.rw.cube))).add (((i 2200).mul m.rp2).mul h4)).sub (((i 13395).mul m.ru0).mul (m.rw.square))).sub (((i 16320).mul m.ru1).mul (m.rw.cube))).sub (((i 19245).mul m.ru2).mul h4)).add (((i 53220).mul m.rv0).mul (m.rw.square))).add (((i 62220).mul m.rv1).mul (m.rw.cube))).add (((i 71220).mul m.rv2).mul h4)).mul m.rL))
  simp only [Nat.cast_ofNat] at p
  have d := p.vanish m.reg eq
  unfold line2 at eq
  unfold line3
  apply mul_left_cancel₀ (show (3:ResidueField O)≠0 by norm_num)
  linear_combination 45*d + 45*nu*eq - (23475*cc*w + 40096*w^3)*m.d - (-111900*cc*w - 180316*w^3)*m.e

end LastAF
end QSR.Integration.Ord.AxisField.Lower
