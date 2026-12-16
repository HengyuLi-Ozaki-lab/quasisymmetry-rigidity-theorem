import QSR.Release2.a3_divergence.divergence_identity
import QSR.Release2.a3_divergence.divergence_estimate

/-! Integrate the local coefficient bounds, complete the square in the even
part, and transfer the coercivity estimate to the physical test function. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth Set MeasureTheory
open scoped Topology
open private compact_upper from QSR.Release2.front_coupling.common_phase
open private D_off from QSR.Release2.front_coupling.phase_energy
set_option maxHeartbeats 2000000

private theorem off_bulk {w : Smooth} {x : V} (off : x∉tsupport w.value) (A : MatrixField) (p : Smooth) :
    gradSq w x=0 ∧ gradBulk A p w x=0 ∧ energy A w x=0 := by
  simp [gradSq,gradProd,gradBulk,twist,driftA,energy,along,total_val,D_off off,mul_val,sub_val,cn_val]

private theorem completed_square (P Q w : Smooth) (pC : CS P) (qC : CS Q) (wC : CS w) (s : ℝ) :
    2*integral (P*Q)-2*s*integral (P*w)-s^2*integral (square w)≤ integral (square (P+Q)) := by
  have pq := CS_mul_right (b:=Q) pC
  have pw := CS_mul_right (b:=w) pC
  have ww : CS (square w) := CS_mul_right wC
  have point := int_mono (a:=cn 2*(P*Q)-cn (2*s)*(P*w)-cn (s^2)*square w)
    (b:=square (P+Q)) (CS_sub (CS_sub (CS_mul_left pq) (CS_mul_left pw)) (CS_mul_left ww))
    (CS_mul_right (CS_add pC qC)) (fun x => by
      simp only [square,mul_val,add_val,sub_val,cn_val]
      nlinarith only [sq_nonneg (P x+s*w x),sq_nonneg (Q x)])
  rwa [int_sub (CS_sub (CS_mul_left pq) (CS_mul_left pw)) (CS_mul_left ww),
    int_sub (CS_mul_left pq) (CS_mul_left pw),int_scale,int_scale,int_scale] at point

theorem conjugated_coercivity (A : MatrixField) (symm : Symmetric A) (p w : Smooth) (hw : CS w)
    {t M K : ℝ} (t1 : 1≤t) (kn : 0≤K) (large : 2*(K+M^2)≤t)
    (gradient : ∀ x∈tsupport w.value, gradSq w x≤gradBulk A p w x+2*M*energy A w x)
    (mass : ∀ x∈tsupport w.value, 1≤2*rateB A p x-2*M*phaseB A p x)
    (zeroth : ∀ x∈tsupport w.value, DA A (phaseC A p) x≤K) :
    t*integral (gradSq w)+(t^3/2)*integral (square w)≤
      integral (square (evenPart A t p w+oddPart A t p w)) := by
  let W := square w
  have wc : CS W := CS_mul_right hw
  have gn := grad_cs hw
  have ec : CS (energy A w) := cs_along _ hw
  have bc := cs_gradBulk A p w hw
  have g := int_mono (a:=gradSq w) (b:=gradBulk A p w+cn (2*M)*energy A w) gn
    (CS_add bc (CS_mul_left ec)) (fun x => by
      by_cases hx : x∈tsupport w.value
      · exact gradient x hx
      · obtain ⟨z,b,e⟩ := off_bulk hx A p
        simp only [add_val,mul_val,z,b,e,mul_zero,add_zero,le_refl])
  rw [int_add bc (CS_mul_left ec),int_scale] at g
  have m := int_mono (a:=W) (b:=cn 2*(rateB A p*W)-cn (2*M)*(phaseB A p*W)) wc
    (CS_sub (CS_mul_left (CS_mul_left wc)) (CS_mul_left (CS_mul_left wc))) (fun x => by
      by_cases hx : x∈tsupport w.value
      · have h := mul_le_mul_of_nonneg_right (mass x hx) (sq_nonneg (w x))
        simp only [W,square,mul_val,sub_val,cn_val]
        linarith only [h]
      · have z : w x=0 := (not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
        simp [W,square,mul_val,sub_val,z])
  rw [int_sub (CS_mul_left (CS_mul_left wc)) (CS_mul_left (CS_mul_left wc)),int_scale,int_scale] at m
  have z := int_mono (a:=DA A (phaseC A p)*W) (b:=cn K*W) (CS_mul_left wc) (CS_mul_left wc)
    (fun x => by
      by_cases hx : x∈tsupport w.value
      · exact mul_le_mul_of_nonneg_right (zeroth x hx) (mul_self_nonneg _)
      · have v : w x=0 := (not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
        simp [W,square,mul_val,v])
  rw [int_scale] at z
  let P := evenPart A t p w
  let Q := oddPart A t p w
  have sq := completed_square P Q w (cs_even A t p w hw) (cs_odd A t p w hw) hw (t*M)
  have eq := cross_identity A symm t p w hw
  have adj := test_even A t p w hw
  change 2*integral (P*Q)=_ at eq
  change integral (P*w)=_ at adj
  rw [eq,adj] at sq
  have tp : 0≤t := by linarith only [t1]
  have balance : t*K+t^2*M^2≤t^3/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right large (sq_nonneg t),
      mul_nonneg (mul_nonneg tp kn) (sub_nonneg.mpr t1)]
  change integral (square w)≤_ at m
  dsimp only [W] at m z
  nlinarith only [sq,mul_le_mul_of_nonneg_left g tp,mul_le_mul_of_nonneg_left m (pow_nonneg tp 3),
    mul_le_mul_of_nonneg_left z tp,mul_le_mul_of_nonneg_right balance (integral_square_nonneg w)]

/-- Same support region, same weight, and both physical orders. The threshold
2(K+M²) absorbs the coefficient and square-completion remainders. -/
theorem physical_divergence_estimate (A : MatrixField) (symm : Symmetric A) (p f : Smooth)
    (hf : CS f) {O : Set V} (inside : tsupport f.value⊆O) {t M K : ℝ} (t1 : 1≤t)
    (kn : 0≤K) (large : 2*(K+M^2)≤t)
    (gradient : ∀ x∈O,∀ w : Smooth,gradSq w x≤gradBulk A p w x+2*M*energy A w x)
    (mass : ∀ x∈O,1≤2*rateB A p x-2*M*phaseB A p x)
    (zeroth : ∀ x∈O,DA A (phaseC A p) x≤K) (upper : ∀ x∈O,gradSq p x≤K) :
    t^3*weighted t p (square f)+t*weighted t p (gradSq f)≤
      (4+4*K)*weighted t p (square (DA A f)) := by
  let w := expScale t p*f
  have wc : CS w := CS_mul_left hf
  have sub : tsupport w.value⊆tsupport f.value := by
    apply closure_mono
    intro x hx nz
    apply hx
    simp [w,mul_val,show f x=0 from nz]
  have val := conjugated_coercivity A symm p w wc t1 kn large (fun x hx => gradient x (inside (sub hx)) w)
    (fun x hx => mass x (inside (sub hx))) (fun x hx => zeroth x (inside (sub hx)))
  have sq : weighted t p (square f)=integral (square w) := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [square,w,mul_val]; ring
  have out : integral (square (evenPart A t p w+oddPart A t p w))=weighted t p (square (DA A f)) := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [square,w,mul_val,add_val,conjugation A symm]; ring
  rw [out] at val
  obtain ⟨J,_,hb⟩ := compact_upper hf (hessSq p).regular.continuous
  have back := (physical_first_second_bounds t p f hf (fun x h => upper x (inside h)) hb).1
  change weighted t p (gradSq f)≤2*integral (gradSq w)+2*t^2*K*integral (square w) at back
  have wp := integral_square_nonneg w
  have gn : 0≤ integral (gradSq w) := integral_nonneg (fun x => by
    simp only [gradSq,gradProd,total_val,mul_val]; exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  have tp : 0≤t := by linarith
  rw [sq]
  nlinarith only [mul_le_mul_of_nonneg_left back tp,
    mul_le_mul_of_nonneg_left val (show 0≤4+4*K by positivity),
    mul_nonneg (show 0≤(2+4*K)*t by positivity) gn,
    mul_nonneg (show 0≤t^3 by positivity) wp]

end QSR.Divergence
#print axioms QSR.Divergence.conjugated_coercivity
#print axioms QSR.Divergence.physical_divergence_estimate
