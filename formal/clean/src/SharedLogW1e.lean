import ClassLogW1e
import ProlongLogW1e
import Diff1LogW1e
import Diff2LogW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

/-- The four moving observations need only the residue derivation and the
three leading equations, independently of the source of the coordinates. -/
theorem sharedLogW1e (co : ConstantsIn O) (g : LogW1e h O η)
    {z p c q e Q E : ResidueField O}
    (nz : z≠0) (mv : c≠p)
    (dz : Pair74 h O η 1 z (z*(c-p)))
    (dp : Pair74 h O η 1 p q) (dc : Pair74 h O η 1 c e)
    (dq : Pair74 h O η 1 q Q)
    (rad : radialW2b 1 z p c q e=0)
    (rate : rateW2b 1 z p c q e Q E=0)
    (ang : angleW2b p c q e Q E=0)
    (root : quadraticW2b 1 z p c q=0) :
    let r := z^2
    p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c) := by
  intro r
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have unit : Pair74 h O η 1 1 0 := by
    simpa only [map_one] using Pair74.cst (h:=h) (η:=η) co (1:ℂ)
  have nr : r ≠ 0 := pow_ne_zero 2 nz
  have dr : Pair74 h O η 1 r (2*r*(c-p)) := by
    unfold r
    convert dz.times dz using 1 <;> ring
  have speed : 2*r*(c-p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero nr) (sub_ne_zero.mpr mv)
  have nn : 1+r ≠ 0 := by
    intro bad
    exact speed (by simpa only [zero_add] using (unit.add dr).zeroLogW1e g bad)
  have tr : Transcendental ℂ r := transcendentalLogW1e co g dr speed
  have ratio : z^2=(1:ResidueField O)^2*r := by rw [one_pow,one_mul]
  have regular : (1:ResidueField O)^2 + z^2 ≠ 0 := by rw [one_pow]; exact nn
  have diff := prolongLogW1e co g unit dz dp dc dq root
  have lin := (obstructionW2b nz regular rad rate ang root diff).1
  obtain ⟨de,dQ,h₀,h₁⟩ := realW2d one_ne_zero ratio rad rate ang root lin
  have h₂ := nextW2d nr de dQ h₀ (d1LogW1e co dr dp dc dq g h₁)
  have h₃ := fourthW2d nr de dQ h₀ (d2LogW1e co dr dp dc dq g h₂)
  have hp : p+r*c=0 := by
    by_contra nonzero
    obtain ⟨trans,ker⟩ := forcedW2e tr nr nn h₀ h₁ h₂ h₃ nonzero
    exact nonsingular2f (determinantW2e trans ker)
  refine ⟨hp,classifyLogW1e co g (1:ℂ) one_ne_zero ?_ nr nn dz dc mv hp ?_ ?_ ?_⟩
  · rw [map_one]; exact ratio
  · rw [map_one]; exact rad
  · rw [map_one]; exact root
  · rw [map_one]; exact lin

end QSR.Integration.Ord.AxisField.Lower
