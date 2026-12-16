import DeepFTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTM

noncomputable def extraF (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  180*m.a^2*(r.f₄ 3-4*r.m₃ 3)

theorem extraF_value (h : Ready u m) (r : Remaining) :
    readW0q h r termExtra=k h^4*W h^2*realInclusion (extraF m r) := by
  change k h^4*W h^2*((((180:ℕ):K)*(realInclusion m.a)^2)*
    (realInclusion (r.f₄ 3)-((4:ℕ):K)*realInclusion (r.m₃ 3)))=_
  simp only [extraF,map_mul,map_sub,map_pow,map_ofNat,Nat.cast_ofNat]

theorem weighted {c a b E : K} (read : c=E^9*a) (corr : E^9*b=E^3*(E^2*k h^2)^2*
    realInclusion (extraF m r)) (n : E≠0) (good : E^5*(a+b)∈O) :
    (c+E^3*(E^2*k h^2)^2*realInclusion (extraF m r))/E^4∈O := by
  rw [read,←corr,←mul_add]
  convert good using 1
  field_simp
  ring

theorem actualF (g : Scene h r O χ t) (rows : FieldRows h r) :
    (exactF.read (inputs h r (eps h))+(eps h)^3*((eps h)^2*k h^2)^2*
      realInclusion (extraF m r))/(eps h)^4∈O := by
  have q := (runCode_spec h r (.pow (.atom 0) 2)).mul (fullF_ok r rows)
  rw [mul_zero] at q
  have v := q.plus (runCode_spec h r termExtra).neg
  rw [zero_add] at v
  have c := (runCode_spec h r (exactF.term src)).plus v.neg
  rw [neg_neg] at c
  have p := CommonTM.transfer (a:=5) (g.spot.box r) c lowFx
  rw [one_pow,mul_one] at p
  have w := CommonTL.project h r (eps h) ord src exactF
  rw [wtFx] at w
  have z : exactF.read (inputs h r (eps h))=(eps h)^9*readW0q h r (exactF.term src) := w rfl
  have y : (eps h)^9*readW0q h r termExtra=
      (eps h)^3*((eps h)^2*k h^2)^2*realInclusion (extraF m r) := by
    rw [extraF_value]
    linear_combination (eps h)^7*k h^4*realInclusion (extraF m r)*(eps h*W h+1)*g.part
  exact weighted z y g.clock.ne p

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
