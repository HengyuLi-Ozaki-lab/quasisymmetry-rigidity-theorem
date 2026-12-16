import Inputs56
import Transfer56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p
theorem physical_high :
    Reduces O (((δ (k h))⁻¹)^5 * (c.e:K)^3 * (d.w:K) * high56 h)
      (12*(residue O c.e)^2*residue O d.w*residue O c.V+
       30*residue O c.e*residue O d.w*residue O c.V*residue O c.U+
       12*residue O c.e*residue O d.T) := by
  obtain ⟨a,u,v,t⟩ := first_rates h p c d
  have e := Reduces.self c.e
  have w := Reduces.self d.w
  have i := p.curv.inv one_ne_zero
  have twelve : Reduces O 12 12 := by simpa only [map_ofNat] using p.base.specialize (12:ℂ)
  have thirty : Reduces O 30 30 := by simpa only [map_ofNat] using p.base.specialize (30:ℂ)
  have left := (((((twelve.mul (a.pow 3)).mul v).mul i).mul (e.pow 2)).mul w)
  have mid := (((((thirty.mul a).mul v).mul u).mul e).mul w)
  have last := ((twelve.mul (a.pow 2)).mul t).mul e
  convert (left.add mid).add last using 1
  · simp only [high56,scaledJet,show 3-1=2 from rfl,show 2/2=1 from rfl,
      show 2-1=1 from rfl,show 1/2=0 from rfl,pow_zero,pow_one]
    ring
  · rw [inv_one]
    ring

theorem y_error (rows : FieldRows h r) {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I) :
    Reduces O (yError h r c d)
      (12*(residue O c.e)^2*residue O d.w*residue O c.V+
       30*residue O c.e*residue O d.w*residue O c.V*residue O c.U+
       12*residue O c.e*residue O d.T) := by
  have g := (physical_small h r p c d hi _ y_support).add (physical_high h p c d)
  rw [zero_add,← mul_add,read_error h r rows] at g
  exact g

end QSR.Integration.Ord.AxisField.Fast
