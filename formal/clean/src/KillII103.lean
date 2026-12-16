import Transport102
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}

/-- In branch II with these two normalized residues, transport of the
constant 6 forces the same derivative as the original two drift laws. -/
theorem killII103 (h : Ready u m) {O : ValuationSubring K}
    {η ρ E T V B G : K} {d g : ResidueField O}
    (co : ConstantsIn O) (gtan : Tangent69 h O η) (nd : d ≠ 0)
    (scale : Reduces O (η/ρ) d) (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E)
    (rv : Reduces O V (-g)) (mem : (B+T)/E ∈ intrinsic h)
    (rt : Reduces O T 0) (rb : Reduces O B 0) (rg : Reduces O G g)
    (rt1 : Reduces O ((ρ*δ T-(-(1+T)*B+T*G))/E) 1)
    (rb1 : Reduces O ((ρ*δ B-(-(1+T+2*(V-1))*B))/E) (2*g))
    (rm : Reduces O ((2*B+G*T+2*T*(T+1))/E) 1)
    (rh : Reduces O ((B+T)/E) 6) (eqB : B=V+T+G) : g=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c : Pair74 h O η 1 6 (d*0) := by
    simpa only [map_ofNat,mul_zero] using (Pair74.cst (h:=h) (η:=η) co (6:ℂ))
  have tr := transport102 h gtan nd scale ne rate rv mem rh c
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have law : Reduces O (ρ*δ (B+T)/E) (12+14*g) := by
    have lin := (((Reduces.one O).add rt).add rg).sub rb
    convert ((rb1.add rt1).sub rm).add ((two.mul rh).mul lin) using 1
    · rw [map_add,eqB]
      ring
    · ring
  have eq := law.unique tr
  linear_combination eq / 8

end QSR.Integration.Ord.AxisField.Lower

