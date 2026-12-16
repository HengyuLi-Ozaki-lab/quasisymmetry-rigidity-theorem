import ClockW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem liftOffsetW0j (g : MovingW0j h O η R) (co : ConstantsIn O)
    (ratio : RatiosW1i h O co) (bad : X h/k h∉O) :
    ∃ C : ℂ, C^2 = -4*(m.a:ℂ)^2 ∧ offsetW1j h C ∈ intrinsic h ∧
      Reduces O (η*offsetW1j h C) 0 := by
  obtain ⟨z,hz,_,q⟩ := ratio.2 bad
  have lift : ∃ C : ℂ, C^2 = -4*(m.a:ℂ)^2 ∧ putConstant co C = z := by
    obtain ⟨C,hC⟩ := IsAlgClosed.exists_pow_nat_eq (-4*(m.a:ℂ)^2) (n:=2) (by decide)
    have eq : (putConstant co C)^2 = z^2 := by
      rw [← map_pow,hC,map_mul,map_neg,map_ofNat,map_pow]
      linear_combination -q
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨C,hC,e⟩
    · exact ⟨-C,by rw [neg_sq,hC],by rw [map_neg,e,neg_neg]⟩
  obtain ⟨C,hC,red⟩ := lift
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mk := l (first_coords h).1
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have mv : V76 h ∈ intrinsic h := mul_mem (pow_mem mk 2) (mem74 h).1
  have ma : realInclusion m.a ∈ intrinsic h := (intrinsic h).algebraMap_mem _
  refine ⟨C,hC,sub_mem (sub_mem mv (mul_mem ((intrinsic h).algebraMap_mem C)
    (sub_mem mx mw))) (mul_mem (pow_mem ma 2) (pow_mem (inv_mem mk) 2)),?_⟩
  have hw := smulW1f g.te g.iw
  have hx : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  have hc := co.specialize C
  rw [red] at hc
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have hv : Reduces O (η*V76 h) z := by
    rw [eq_inv_of_mul_eq_one_left g.one,←div_eq_inv_mul]
    exact hz
  unfold offsetW1j
  convert (hv.sub (hc.mul (hx.sub hw))).sub (g.te.mul ((ha.pow 2).mul (g.st.pow 2))) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
