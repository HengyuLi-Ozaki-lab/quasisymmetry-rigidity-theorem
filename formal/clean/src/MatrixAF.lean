import FinalAE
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





structure Motion (M : IntermediateField ℂ K) (O : ValuationSubring K) (cc w A Bv C L D E nu u0 u1 u2 v0 v1 v2 p0 p1 p2 : ResidueField O) : Prop where
  reg : ∀ z∈M, δ z/z∈O
  rcc : DiffPair68 M δ O cc 0
  rw : DiffPair68 M δ O w (-cc-w^2)
  rA : DiffPair68 M δ O A (D-nu*A)
  rBv : DiffPair68 M δ O Bv (E-nu*Bv)
  rC : DiffPair68 M δ O C (2*(A-Bv)-nu*C)
  rL : DiffPair68 M δ O L (-(2/3*w)*L-nu*L)
  ru0 : DiffPair68 M δ O u0 0
  ru1 : DiffPair68 M δ O u1 0
  ru2 : DiffPair68 M δ O u2 0
  rv0 : DiffPair68 M δ O v0 0
  rv1 : DiffPair68 M δ O v1 0
  rv2 : DiffPair68 M δ O v2 0
  rp0 : DiffPair68 M δ O p0 0
  rp1 : DiffPair68 M δ O p1 0
  rp2 : DiffPair68 M δ O p2 0

  d : 45*D= -53*A*w + 278*Bv*w + C*(19*cc - 78*w^2) + L*(45*u0 + 45*u1*w + 45*u2*w^2)
  e : 45*E= 58*A*w - 103*Bv*w + C*(-14*cc + 18*w^2) + L*(45*v0 + 45*v1*w + 45*v2*w^2)

noncomputable def line0 {F : Type} [Field F] (cc w A Bv C L p0 p1 p2 : F) :=
  (13*w)*A+(-40*w)*Bv+(-2*cc + 21*w^2)*C+(p0 + p1*w + p2*w^2)*L

noncomputable def line1 {F : Type} [Field F] (cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2 : F) :=
  (-255*cc - 568*w^2)*A+(660*cc + 2548*w^2)*Bv+(-361*cc*w - 1208*w^3)*C+(-15*cc*p1 - 30*cc*p2*w - 10*p0*w - 25*p1*w^2 - 40*p2*w^3 + 195*u0*w + 195*u1*w^2 + 195*u2*w^3 - 600*v0*w - 600*v1*w^2 - 600*v2*w^3)*L

noncomputable def line2 {F : Type} [Field F] (cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2 : F) :=
  (23475*cc*w + 40096*w^3)*A+(-111900*cc*w - 180316*w^3)*Bv+(720*cc^2 + 54877*cc*w^2 + 84416*w^4)*C+(450*cc^2*p2 + 150*cc*p0 + 900*cc*p1*w + 2550*cc*p2*w^2 - 6750*cc*u0 - 9675*cc*u1*w - 12600*cc*u2*w^2 + 18900*cc*v0 + 27900*cc*v1*w + 36900*cc*v2*w^2 + 250*p0*w^2 + 1000*p1*w^3 + 2200*p2*w^4 - 13395*u0*w^2 - 16320*u1*w^3 - 19245*u2*w^4 + 53220*v0*w^2 + 62220*v1*w^3 + 71220*v2*w^4)*L

noncomputable def line3 {F : Type} [Field F] (cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2 : F) :=
  (-330525*cc^2 - 3088260*cc*w^2 - 3466312*w^4)*A+(1656900*cc^2 + 14163660*cc*w^2 + 15488152*w^4)*Bv+(-975435*cc^2*w - 6897604*cc*w^3 - 7189352*w^5)*C+(-13500*cc^2*p1 - 81000*cc^2*p2*w + 145125*cc^2*u1 + 378000*cc^2*u2*w - 418500*cc^2*v1 - 1107000*cc^2*v2*w - 9000*cc*p0*w - 67500*cc*p1*w^2 - 234000*cc*p2*w^3 + 821475*cc*u0*w + 1328400*cc*u1*w^2 + 2010825*cc*u2*w^3 - 3464100*cc*v0*w - 5175900*cc*v1*w^2 - 7427700*cc*v2*w^3 - 10000*p0*w^3 - 55000*p1*w^4 - 154000*p2*w^5 + 1137240*u0*w^3 + 1499040*u1*w^4 + 1948590*u2*w^5 - 4833540*v0*w^3 - 6126840*v1*w^4 - 7690140*v2*w^5)*L

variable [CharZero (ResidueField O)] {M : IntermediateField ℂ K}
  {cc w A Bv C L D E nu u0 u1 u2 v0 v1 v2 p0 p1 p2 : ResidueField O}

theorem advance0 (m : Motion M O cc w A Bv C L D E nu u0 u1 u2 v0 v1 v2 p0 p1 p2)
    (eq : line0 cc w A Bv C L p0 p1 p2=0) : line1 cc w A Bv C L u0 u1 u2 v0 v1 v2 p0 p1 p2=0 := by
  have i := DiffPair68.num M δ O
  have p := ((((((i 13).mul m.rw).mul m.rA).add ((((i 40).neg).mul m.rw).mul m.rBv)).add (((((i 2).neg).mul m.rcc).add ((i 21).mul (m.rw.square))).mul m.rC)).add (((m.rp0.add (m.rp1.mul m.rw)).add (m.rp2.mul (m.rw.square))).mul m.rL))
  simp only [Nat.cast_ofNat] at p
  have d := p.vanish m.reg eq
  unfold line0 at eq
  unfold line1
  apply mul_left_cancel₀ (show (3:ResidueField O)≠0 by norm_num)
  linear_combination 45*d + 45*nu*eq - (13*w)*m.d - (-40*w)*m.e

end LastAF
end QSR.Integration.Ord.AxisField.Lower
