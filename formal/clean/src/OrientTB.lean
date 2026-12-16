import JetTB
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
namespace CommonTB
open FaceZ




variable {η γ ρ : K} {R D Y Q : ResidueField O} {i : ℂ}

theorem orient (g : ClockW0j h O η R) {z : ResidueField O} (hz : z^2= -(R+1)^2) :
    ∃ i : ℂ, i^2= -1 ∧ z= -putConstant g.co i*(R+1) := by
  have j := root (putConstant g.co) Complex.I_sq
  have f : (z+putConstant g.co Complex.I*(R+1))*(z-putConstant g.co Complex.I*(R+1))=0 := by
    linear_combination hz-(R+1)^2*j
  rcases mul_eq_zero.mp f with a|a
  · exact ⟨Complex.I,Complex.I_sq,by linear_combination a⟩
  refine ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],?_⟩
  rw [map_neg]
  linear_combination a

theorem small (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R))
    (rt : Reduces O (η*torque h) (-putConstant g.co i*(R+1))) :
    Reduces O (η*shift h i) 0 := by
  have small : Reduces O (η*tilt h i) (-R) := by
    rw [tilt,mul_add]
    have a : turn i*realInclusion m.a*((k h)⁻¹)^2∈O :=
      O.toSubring.mul_mem (O.toSubring.mul_mem (g.co i) (g.co (m.a:ℂ)))
        (O.pow_mem (as_member g.st) 2)
    simpa only [add_zero] using rw.add (smulW1f g.te a)
  have ri : Reduces O (turn i) (putConstant g.co i) := g.co.specialize i
  have l : realInclusion m.lam/2∈O := by
    simpa only [map_div₀,map_ofNat] using g.co ((m.lam:ℂ)/2)
  have eq := (rt.sub (ri.mul (small.sub (CommonTA.dx g).1))).sub (smulW1f g.te l)
  unfold shift
  convert eq using 1 <;> ring

theorem formula (h : Ready u m) (hi : i^2= -1) :
    shift h i=torque h-realInclusion m.lam/2-turn i*(W h-X h)+realInclusion m.a/k h^2 := by
  have j : (turn i)^2= -1 := root (algebraMap ℂ K) hi
  unfold shift tilt
  rw [div_eq_mul_inv (realInclusion m.a),←inv_pow]
  linear_combination -(realInclusion m.a*(k h)⁻¹^2)*j

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
