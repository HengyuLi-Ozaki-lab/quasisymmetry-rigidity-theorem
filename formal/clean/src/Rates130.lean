import Assembly129
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7600000
set_option maxRecDepth 13000

private theorem normalize130 {ρ G E T V U F L C : K} (ng : G ≠ 0)
    (de : ρ*δ E=(1-(V-1))*E) (dt : ρ*δ T=U-T^2-(V-1)*T)
    (dv : ρ*δ V=F-(1+2*(V-1))*V) (du : ρ*δ U=L-(T+2*(V-1))*U)
    (dg : ρ*δ G=(-(V-1+T)+E*C)*G) :
    let x := T/G
    let z := E/G^2
    let v₁ := V/G
    let u₁ := U/G
    let f := F/G
    let l := L/G
    G ≠ 0 ∧ ρ*δ G=G*(1-G*(v₁+x)+E*C) ∧
    ρ*δ x=u₁-E*x*C ∧ ρ*δ z=z*(G*(v₁+2*x)-2*E*C) ∧
    ρ*δ v₁=f+G*v₁*(x-v₁)-E*C*v₁ ∧ ρ*δ u₁=l+(1-G*v₁-E*C)*u₁ := by
  intro x z v₁ u₁ f l
  have quot (w : K) : ρ*δ (w/G)=(ρ*δ w*G-w*(ρ*δ G))/G^2 := by
    rw [deriv_div δ _ _ ng]
    ring
  refine ⟨ng,?_,?_,?_,?_,?_⟩
  · unfold v₁ x
    rw [dg]
    field_simp
    ring
  · unfold x u₁
    rw [quot,dt,dg]
    field_simp
    ring
  · unfold z v₁ x
    rw [deriv_div δ _ _ (pow_ne_zero 2 ng),← mul_div_assoc,mul_sub,
      ← mul_assoc,de,mul_left_comm ρ E,Derivation.leibniz_pow]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    rw [mul_left_comm ρ (2:K),mul_left_comm ρ G,dg]
    field_simp
    ring
  · unfold v₁ f x
    rw [quot,dv,dg]
    field_simp
    ring
  · unfold u₁ l v₁
    rw [quot,du,dg]
    field_simp
    ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- Normalized jet identities in the original field. Chart95 already
ensures δZ ≠ 0, since the normalized rate has nonzero residue. -/
theorem rates130 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {v : ResidueField O} {η : K} {i : ℂ} {b d : ResidueField O}
    (chart : Chart95 h r O co v η i b d) :
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*realInclusion m.a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
    let C := 2*ρ*X h/E
    let x := T/G
    let z := E/G^2
    let v₁ := V/G
    let u₁ := U/G
    let f := F/G
    let l := L/G
    G ≠ 0 ∧ ρ*δ G=G*(1-G*(v₁+x)+E*C) ∧
    ρ*δ x=u₁-E*x*C ∧ ρ*δ z=z*(G*(v₁+2*x)-2*E*C) ∧
    ρ*δ v₁=f+G*v₁*(x-v₁)-E*C*v₁ ∧ ρ*δ u₁=l+(1-G*v₁-E*C)*u₁ := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro Z J ρ E T V U F L G C
  obtain ⟨de,dt,dv,du,dg,_⟩ := rates102 h r chart
  obtain ⟨_,_,_,_,nd,_,_,_,_,_,nZ,nJ,_,_,_,rate,_⟩ := chart
  have nz : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nZ nz
  have na : realInclusion m.a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nA := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have ng : G ≠ 0 := div_ne_zero (mul_ne_zero na nr)
    (mul_ne_zero (mul_ne_zero two_ne_zero nA) nJ)
  exact normalize130 ng de dt dv du dg

end QSR.Integration.Ord.AxisField.Lower
