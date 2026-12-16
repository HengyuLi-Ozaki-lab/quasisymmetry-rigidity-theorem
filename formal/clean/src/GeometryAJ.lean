import DriftAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem geometry (g : Tangent69 h O (X h)⁻¹) {y : K} (my : y∈intrinsic h)
    (j : ℂ) :
    let η := (X h)⁻¹
    let x := x2g h
    Flow h η (η*y) (η^2*δ y) (η^2*δ x) (η^3*δ (δ x)) (η^4*δ (δ (δ x)))
      (η^3*δ (δ y)) (η^4*δ (δ (δ y))) (η*k h^2) (W h) (algebraMap ℂ K j) (δ (W h)) := by
  intro η x
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := lo (first_coords h).2.1
  have mx : x∈intrinsic h := sub_mem (lo (first_coords h).2.2.2) mw
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nx : X h ≠ 0 := fun hz => g.ne (by rw [hz,inv_zero])
  have hx : η*X h=1 := inv_mul_cancel₀ nx
  have dk : η*δ (k h)=k h := by
    unfold X at hx
    rw [←mul_div_assoc] at hx
    exact (div_eq_one_iff_eq nk).mp hx
  have me : η∈intrinsic h := g.inside
  have de : δ η = -(η^2*δ x + η^2*δ (W h)) := by
    unfold η x x2g
    rw [Derivation.leibniz_inv,smul_eq_mul,map_sub]
    ring
  have md {z : K} (m : z∈intrinsic h) : δ z∈intrinsic h := intrinsic_stable h _ m
  refine ⟨me,mul_mem me my,mul_mem (pow_mem me 2) (md my),mul_mem (pow_mem me 2) (md mx),
    mul_mem (pow_mem me 3) (md (md mx)),mul_mem (pow_mem me 4) (md (md (md mx))),
    mul_mem (pow_mem me 3) (md (md my)),mul_mem (pow_mem me 4) (md (md (md my))),
    mul_mem me (pow_mem mk 2),mw,(intrinsic h).algebraMap_mem _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have u := jetstep 1 y de
    rw [pow_one] at u
    rw [u]
    push_cast
    ring
  · rw [jetstep 2 (δ y) de]
    push_cast
    ring
  · rw [jetstep 2 (δ x) de]
    push_cast
    ring
  · rw [jetstep 3 (δ (δ x)) de]
    push_cast
    ring
  · rw [jetstep 3 (δ (δ y)) de]
    push_cast
    ring
  · simp only [sq,Derivation.leibniz,smul_eq_mul,de]
    linear_combination 2*η*k h*dk
  · rw [de]
    ring
  · exact mul_comm _ _
  · rw [Derivation.map_algebraMap,mul_zero]

theorem Flow.energy {uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd : K} {E d : ResidueField O}
    (f : Flow h η uu vv xx1 xx2 xx3 yy2 yy3 tt ww jj wwd)
    (rp : Reduces O xx1 0) (re : Reduces O η 0)
    (rw₁ : Reduces O wwd d) (ee : Reduces O (ρ*η^2) E) :
    Pair74 h O η ρ E 0 := by
  have ep : Reduces O (-(xx1+wwd*η^2)) 0 := by
    simpa using (rp.add (rw₁.mul (re.pow 2))).neg
  refine ⟨_,pow_mem f.mη 2,ee,?_⟩
  convert (ee.mul ep).add (ee.mul ep) using 1
  · rw [sq η,Derivation.leibniz,smul_eq_mul]
    linear_combination 2*ρ*η*f.dη
  · ring

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
