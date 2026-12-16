import DetCoeff50

/-! Scale after differentiating the alternating angular product. Both
fourth derivatives are handled in the same auxiliary chart. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem angular_rate (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    (p : FirstCenter h O) (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h)) {I : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (b : FastChart O (scaledJet h c.e d.w 4 (k h)) (scaledJet h c.e d.w 4 (j h))) :
    Reduces O (((δ (k h))⁻¹)^5 * (c.e:K)^3 * (d.w:K) * (b.e:K) * δ (angularA h r))
      (2*(residue O b.e*((residue O c.e + residue O c.U)*residue O d.T -
        residue O c.V*I)+residue O b.V)) := by
  let ε := (δ (k h))⁻¹
  have i : Reduces O (ε^3*(c.e:K)^2*(d.w:K)*δ (δ (δ (k h)))) I := by
    simp only [scaledJet,show 3-1=2 from rfl,show 2/2=1 from rfl,pow_one] at hi
    exact hi
  have j3 : Reduces O (ε^3*(c.e:K)^2*(d.w:K)*δ (δ (δ (j h)))) (residue O d.T) := by
    refine ⟨d.T,?_,rfl⟩
    rw [d.scaled]
    change (d.w:K) * ((c.e:K)^2 * (ε^3 * δ (δ (δ (j h))))) = _
    ring
  have lift4 {x : K} {z : O} (eq : (z:K) = (b.e:K) * scaledJet h c.e d.w 4 x) :
      Reduces O (ε^4*(c.e:K)^3*(d.w:K)*(b.e:K)*δ (δ (δ (δ x)))) (residue O z) := by
    refine ⟨z,?_,rfl⟩
    rw [eq]
    simp only [scaledJet,show 4-1=3 from rfl,show 3/2=1 from rfl,pow_one]
    change (b.e:K)*(ε^4*(c.e:K)^3*(d.w:K)*δ (δ (δ (δ x)))) = _
    ring
  obtain ⟨x,dx⟩ := angular_left h r p c
  obtain ⟨y,dy⟩ := angular_right h r p c
  have e := Reduces.self b.e
  have a := ((e.mul dx).mul j3).add (x.mul (lift4 b.second))
  have l := ((e.mul dy).mul i).add (y.mul (lift4 b.first))
  convert a.sub l using 1
  · simp only [angularA,map_sub,Derivation.leibniz]
    simp only [ε,smul_eq_mul]
    ring
  · ring

end QSR.Integration.Ord.AxisField.Fast
