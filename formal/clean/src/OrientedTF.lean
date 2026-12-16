import FlightTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


variable {p : Frame h O E s ρ d} {i : ℂ} {χ A B C : ResidueField O}

theorem Flight.vSequence (z : Flight p i χ A B C) :
    Jet p (E*sh1 h i) 0 (d*C) ∧
    Jet p (E^2*sh2 h i) 0 ((d-1)*(d*C)) ∧
    Jet p (E^3*sh3 h i) 0 ((d-2)*((d-1)*(d*C))) := by
  have u := z.offset
  obtain ⟨_,m0,m1,m2⟩ := shiftMem h i
  have v : Jet p (E^1*sh1 h i) 0 (d*C) := by
    convert (z.uv.derive m0).add u using 1
    · rw [act,pow_one]
      linear_combination E*(offset1 h i)
    · ring
    ring
  have w : Jet p (E^2*sh2 h i) 0 ((d-1)*(d*C)) := by
    have q := (Jet.next 1 v m1 z.rd).sub ((p.lit 2).mul u)
    rw [Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat] at q
    convert q using 1
    · linear_combination E^2*(offset2 h i)-
        2*turn i*E*(δ (tilt h i)+(tilt h i)^2)*z.part
    · ring
    ring
  have t : Jet p (E^3*sh3 h i) 0 ((d-2)*((d-1)*(d*C))) := by
    have q := (Jet.next 2 w m2 z.rd).add ((p.lit 6).mul u)
    simp only [Nat.cast_ofNat] at q
    convert q using 1
    · linear_combination E^3*(offset3 h i)+
        6*turn i*E*(δ (tilt h i)+(tilt h i)^2)*(E*tilt h i+1)*z.part
    · ring
    ring
  rw [pow_one] at v
  exact ⟨v,w,t⟩

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
