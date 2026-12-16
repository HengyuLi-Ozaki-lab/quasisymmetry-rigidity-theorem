import BundleTG
import TurnTG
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
namespace CommonTG
open FaceZ





open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


theorem Place.old (p : Place h O) (r : Remaining) :
    Raw O (CommonTF.old h r) (X h) (torque h) := by
  have tail (j : ℕ) (j0 : 26≤j) : CommonTF.old h r j=0 := by
    unfold CommonTF.old entry
    split_ifs <;> first | exact Nat.cast_zero | omega
  refine ⟨?_,fun j l => tail j (by omega),?_,?_⟩
  · intro j l
    rcases l with l|l
    · interval_cases j
      · exact p.memk
      · exact p.ik
      · exact p.co (m.a:ℂ)
      · exact p.co (m.b:ℂ)
      · exact p.co (m.lam:ℂ)
      · exact p.co (r.K₀:ℂ)
      · exact p.co ((r.p₂ 0):ℂ)
      · exact p.co ((r.p₂ 1):ℂ)
      · exact p.co ((r.p₂ 2):ℂ)
      · exact p.co ((r.m₂ 0):ℂ)
      · exact p.co ((r.m₂ 1):ℂ)
      · exact p.co ((r.m₂ 2):ℂ)
      · exact p.co ((r.f₃ 0):ℂ)
      · exact p.co ((r.f₃ 1):ℂ)
      · exact p.co ((r.f₃ 2):ℂ)
      · exact p.co ((r.f₃ 3):ℂ)
      · exact p.co (r.n₂:ℂ)
      exact p.mw
    rw [tail j (by omega)]
    exact O.zero_mem
  · intro j l u
    interval_cases j <;> rfl
  intro j l u
  interval_cases j <;> rfl

theorem Place.tilt_mem (p : Place h O) (i : ℂ) : tilt h i∈O :=
  O.toSubring.add_mem p.mw (O.toSubring.mul_mem
    (O.toSubring.mul_mem (p.co i) (p.co (m.a:ℂ))) (O.pow_mem p.ik 2))

theorem Place.shifted (p : Place h O) (r : Remaining) (i : ℂ) :
    Raw O (center h r i) (X h) (shift h i) := by
  have o := p.old r
  refine ⟨?_,?_,?_,?_⟩
  · intro j l
    unfold center
    split_ifs
    · exact p.tilt_mem i
    · omega
    · exact p.co i
    · simpa only [map_div₀,map_ofNat] using p.co ((m.lam:ℂ)/2)
    exact o.low j l
  · intro j l
    unfold center
    split_ifs <;> first | exact o.tail j l | omega
  · intro j l u
    interval_cases j <;> rfl
  intro j l u
  interval_cases j <;> rfl

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
