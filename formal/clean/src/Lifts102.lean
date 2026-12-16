import Assembly100

/-! Normalize the first and second jets in the large-factor clock.
The last rate uses the two leading residues of k⁻² X and k⁻² Z. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6600000
set_option maxRecDepth 14000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem lifts102 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {co : ConstantsIn O} {η : K} {i : ℂ} {v b d u₁ z₂ u₂ γ : ResidueField O}
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ) :
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*realInclusion m.a)
    let g₀ := realInclusion m.a*ρ/(2*(k h)⁻¹^2*J)
    Reduces O (η/ρ) d ∧ Reduces O (ρ*δ J/J) (u₁/d) ∧
    Reduces O (ρ^2*δ^[2] Z/Z) (z₂/d^2) ∧ Reduces O (ρ^2*δ^[2] J/J) (u₂/d^2) ∧
    Reduces O g₀ (putConstant co (m.a:ℂ)*γ/(2*d)) ∧ Reduces O (2*ρ*X h/E) 1 := by
  intro Z J ρ E g₀
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,nb,nx,nd,hb,_,_,_,_,nZ,nJ,rZ,_,_,rate,_⟩ := chart
  obtain ⟨s₁,r₂,s₂,rg⟩ := pt
  have rr : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact rate
  obtain ⟨nh,nr⟩ := div_ne_zero_iff.mp (rr.nonzero nd)
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have changeRate (Y L : K) {z : ResidueField O} (n : ℕ)
      (red : Reduces O (η^n*Y/L) z) : Reduces O (ρ^n*Y/L) (z/d^n) := by
    convert red.div (rr.pow n) (pow_ne_zero _ nd) using 1
    rw [div_pow η ρ n,div_div_eq_mul_div (η^n*Y/L)]
    apply (eq_div_iff (pow_ne_zero n nh)).mpr
    ring
  refine ⟨rr,?_,changeRate _ Z 2 r₂,changeRate _ J 2 s₂,?_,?_⟩
  · simpa only [pow_one] using changeRate (δ J) J 1 (by rw [pow_one];exact s₁ :
      Reduces O (η^1*δ J/J) u₁)
  · unfold g₀ J
    convert (ra.mul rg).div (two.mul rr) (mul_ne_zero two_ne_zero nd) using 1
    field_simp [nh,nk,nJ,nr]
    ring
  · have rx := hb.inv nb
    rw [inv_div,div_inv_eq_mul] at rx
    have n2x := mul_ne_zero two_ne_zero nx
    have ratio := (two.mul ((two.mul ra).mul rx)).div rZ n2x
    rw [← div_eq_mul_inv (2*putConstant co (m.a:ℂ)) b,div_self n2x] at ratio
    unfold E
    rw [div_div_eq_mul_div]
    convert ratio using 1
    unfold Z
    field_simp [nk,nZ,nr]
    ring

end QSR.Integration.Ord.AxisField.Lower
