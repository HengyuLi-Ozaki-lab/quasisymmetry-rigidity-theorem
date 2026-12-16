import QSR.Release2.front_coupling.phase_energy

noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target Smooth MeasureTheory Set
open scoped ContDiff Topology

private theorem mixed_eq (i j : Fin 3) (a : Smooth) : D i (D j a)=D j (D i a) := by
  apply Smooth.mk.injEq .. |>.mpr
  exact funext (D_comm i j a)

private theorem ibp (a b : Smooth) (ha : CS a) (hb : CS b) (i : Fin 3) :
    integral (a*D i b)= -integral (D i a*b) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume) (v:=basisVec i)
    (((D i a)*b).regular.continuous.integrable_of_hasCompactSupport (CS_mul_left hb))
    ((a*D i b).regular.continuous.integrable_of_hasCompactSupport (CS_mul_right ha))
    ((a*b).regular.continuous.integrable_of_hasCompactSupport (CS_mul_right ha))
    (a.regular.differentiable (by simp)) (b.regular.differentiable (by simp))

private theorem integral_swap (a b : Smooth) : integral (a*b)=integral (b*a) :=
  integral_congr_ae (ae_of_all _ fun x => mul_comm (a x) (b x))

theorem hessian_pair (w : Smooth) (hw : CS w) (i j : Fin 3) :
    integral (D i (D i w)*D j (D j w)) = integral (square (D j (D i w))) := by
  have d1 := ibp (D i w) (D j (D j w)) (CS_D hw i) (CS_D (CS_D hw j) j) i
  rw [mixed_eq i j (D j w)] at d1
  have d2 := ibp (D i w) (D i (D j w)) (CS_D hw i) (CS_D (CS_D hw j) i) j
  rw [mixed_eq i j w] at d1 d2
  change _=integral (D j (D i w)*D j (D i w))
  linarith

/-- Exact equality between integrated Cartesian Hessian and Laplacian energies. -/
theorem hessian_energy_eq_laplacian (w : Smooth) (hw : CS w) :
    integral (hessSq w)=integral (square (lap w)) := by
  let a := fun i j => D i (D i w)*D j (D j w)
  have ca (i j) : CS (a i j) := CS_mul_right (CS_D (CS_D hw i) i)
  have ch (i j) : CS (square (D i (D j w))) := CS_mul_right (CS_D (CS_D hw j) i)
  have eqn (x : V) : square (lap w) x=total (fun i => total (a i)) x := by
    simp only [a,square,lap,total,add_val,mul_val]
    ring
  have ints : integral (square (lap w))=integral (total fun i => total (a i)) :=
    integral_congr_ae (ae_of_all _ eqn)
  rw [ints,int_total (fun i => CS_total (ca i)),hessSq,int_total (fun i => CS_total (ch i))]
  simp_rw [int_total (ca _),int_total (ch _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact (hessian_pair w hw i j ▸ congrArg (fun b => integral (square b)) (mixed_eq i j w) :
    integral (square (D i (D j w)))=integral (a i j))

private theorem sym_val (t : ℝ) (p w : Smooth) (x : V) :
    sym t p w x=lap w x+t^2*gradSq p x*w x := by
  simp only [sym,symPart,lap,gradSq,gradProd,total,add_val,mul_val,cn_val]
  ring

theorem grad_integral_nonnegative (a : Smooth) : 0≤ integral (gradSq a) :=
  integral_nonneg (fun x => by simp only [gradSq,gradProd,total_val,mul_val]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem hessian_cs {w : Smooth} (hw : CS w) : CS (hessSq w) :=
  CS_total (fun i => CS_total (fun j => CS_mul_right (CS_D (CS_D hw j) i)))

/-- All three orders controlled with one constant fixed by the phase and support region. -/
theorem carleman_three_orders (p w : Smooth) (hw : CS w) {t c M K G : ℝ}
    (large : 1≤t) (cp : 0<c) (kn : 0≤K) (scale : 8*(M+1)^2+K≤c*t)
    (hp : PhaseBounds p (tsupport w.value) c M K)
    (upper : ∀ x∈tsupport w.value, gradSq p x≤G) :
    let L := integral (square (both t p w))
    let H := integral (hessSq w)
    3*c*t^3*integral (square w)≤L ∧ 4*t*integral (gradSq w)≤L ∧
      t⁻¹*H≤(4+2*G^2/(3*c))*L := by
  intro L H
  have base := carleman_first p w hw large kn scale hp
  change _≤L at base
  have tp : 0<t := by linarith
  have nA := integral_square_nonneg (sym t p w)
  have nW := integral_square_nonneg w
  have nL : 0≤L := integral_square_nonneg _
  have n1 := grad_integral_nonnegative w
  have gnn := mul_nonneg (show 0≤4*t by positivity) n1
  have wnn := mul_nonneg (show 0≤3*c*t^3 by positivity) nW
  have ca : CS (square (sym t p w)) := by
    apply CS_mul_right (CS_total (fun i => CS_add (CS_D (CS_D hw i) i) (CS_mul_left hw)))
  have cw : CS (square w) := CS_mul_right hw
  have cl : CS (square (lap w)) := CS_mul_right (CS_total (fun i => CS_D (CS_D hw i) i))
  have strong := int_mono (a:=square (lap w)) (b:=cn 2*square (sym t p w)+cn (2*t^4*G^2)*square w) cl
    (CS_add (CS_mul_left ca) (CS_mul_left cw)) (fun x => by
      simp only [add_val,mul_val,cn_val,square]
      have sv := sym_val t p w x
      by_cases h : x∈tsupport w.value
      · have g := (hp.gradient x h).trans' cp.le
        have gu := upper x h
        have us := mul_self_le_mul_self g gu
        have eqn : lap w x=sym t p w x-t^2*gradSq p x*w x := by linarith
        rw [eqn]
        nlinarith only [sq_nonneg (sym t p w x + t^2*gradSq p x*w x),
          mul_le_mul_of_nonneg_left us (show 0≤2*t^4*(w x)^2 by positivity)]
      · have z : w x=0 := (not_mem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
        rw [z] at sv ⊢
        nlinarith only [sv,sq_nonneg (sym t p w x),congrArg (fun b : ℝ => b^2) sv])
  rw [int_add (CS_mul_left ca) (CS_mul_left cw),int_scale,int_scale,← hessian_energy_eq_laplacian w hw] at strong
  change H≤_ at strong
  have wbd : 3*c*t^3*integral (square w)≤L := by linarith
  refine ⟨wbd,by linarith,?_⟩
  have ab : integral (square (sym t p w))≤2*L := by linarith
  have fromW := mul_le_mul_of_nonneg_left wbd (show 0≤2*G^2*t by positivity)
  have cb : 0<3*c := by positivity
  field_simp [tp.ne',cb.ne',cp.ne']
  rw [div_le_div_iff₀ tp cb]
  nlinarith only [fromW,mul_le_mul_of_nonneg_left strong (show 0≤3*c by positivity),
    mul_le_mul_of_nonneg_left ab (show 0≤6*c by positivity),
    mul_nonneg (show 0≤12*c*L by positivity) (sub_nonneg.mpr large)]

#print axioms hessian_energy_eq_laplacian
#print axioms carleman_three_orders
end QSR.FrontCarleman
