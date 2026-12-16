import QSR.ControlWitnessData
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Critical circle and normal Hessian for the actual positive control. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.LocalJet QSR.Target Matrix Set Filter
open scoped ContDiff Topology

def gamma (t : ℝ) : V := ![Real.cos t,Real.sin t,0]
def axisNormal : V := ![0,0,1]

private theorem proj_d (x : V) (i : Fin 3) :
    HasFDerivAt (fun y : V => y i) (ContinuousLinearMap.proj i : V →L[ℝ] ℝ) x :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt

private abbrev qLinear (x : V) := (x 0 • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)+x 0 • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ))+
    (x 1 • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)+x 1 • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ))
private theorem q_d (x : V) : HasFDerivAt q (qLinear x) x := by
  unfold q
  simpa only [pow_two] using ((proj_d x 0).mul (proj_d x 0)).add ((proj_d x 1).mul (proj_d x 1))

theorem psi_fderiv (x v : V) : fderiv ℝ psi x v =
    (q x-1)*(x 0*v 0+x 1*v 1)+2*x 2*v 2 := by
  have d := ((q_d x).sub_const 1).const_mul (1/2:ℝ)
  have h := DFunLike.congr_fun ((d.mul d).add ((proj_d x 2).mul (proj_d x 2))).fderiv v
  change fderiv ℝ (fun y => ((q y-1)/2)^2+(y 2)^2) x v=_
  simp only [div_eq_inv_mul,pow_two,one_div,mul_one] at h ⊢
  rw [h]
  simp [qLinear,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem grad_psi (x : V) : grad psi x= ![(q x-1)*x 0,(q x-1)*x 1,2*x 2] := by
  ext i
  fin_cases i <;> simp [grad,psi_fderiv,basisVec,Pi.single_apply]

private theorem gamma_deriv (t : ℝ) :
    HasDerivAt gamma ![-Real.sin t,Real.cos t,0] t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos _
  · exact Real.hasDerivAt_sin _
  · exact hasDerivAt_const _ _

theorem gamma_param : AxisParam gamma := by
  refine ⟨contDiff_pi.mpr ?_,?_,?_⟩
  · intro i; fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
    · exact contDiff_const
  · intro t h
    rw [(gamma_deriv t).deriv] at h
    have s := congrFun h 0
    have c := congrFun h 1
    simp at s c
    simpa [s,c] using Real.sin_sq_add_cos_sq t
  · intro s t
    constructor
    · intro h
      have c : Real.cos s=Real.cos t := congrFun h 0
      have n : Real.sin s=Real.sin t := congrFun h 1
      have both : Real.cos (s-t)=1 := by
        rw [Real.cos_sub,c,n]
        nlinarith only [Real.sin_sq_add_cos_sq t]
      obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp both
      exact ⟨k,by linarith only [hk]⟩
    · rintro ⟨k,rfl⟩
      simp [gamma,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem q_gamma (t : ℝ) : q (gamma t)=1 := by
  simp [q,gamma,add_comm]

theorem gamma_range (x : V) : x∈range gamma ↔ q x=1 ∧ x 2=0 := by
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨q_gamma _,rfl⟩
  · rintro ⟨hq,hz⟩
    let c : ℂ := ⟨x 0,x 1⟩
    have n : ‖c‖=1 := by
      rw [Complex.norm_def]
      change Real.sqrt (x 0*x 0+x 1*x 1)=1
      simpa [sq] using congrArg Real.sqrt (show (x 0)^2+(x 1)^2=1 from hq)
    have cn : c≠0 := by intro h; simp [h] at n
    refine ⟨c.arg,?_⟩
    ext i; fin_cases i
    · change Real.cos c.arg=x 0; rw [Complex.cos_arg cn,n,div_one]
    · change Real.sin c.arg=x 1; rw [Complex.sin_arg,n,div_one]
    · exact hz.symm

theorem gamma_inside : range gamma ⊆ omega := by
  rintro _ ⟨t,rfl⟩
  change ((q (gamma t)-1)/2)^2+0^2<(1:ℝ)/16
  rw [q_gamma]; norm_num

theorem q_positive_on_closure {x : V} (h : x∈closure omega) : 0<q x := by
  have c : Continuous psi := by unfold psi q; fun_prop
  have inc : closure omega ⊆ {x | psi x≤1/16} := closure_minimal (fun y (hy : y∈omega) => (show psi y<1/16 from hy).le) (isClosed_le c continuous_const)
  have low := inc h
  change ((q x-1)/2)^2+(x 2)^2 ≤ (1:ℝ)/16 at low
  by_contra! no
  nlinarith only [low,sq_nonneg (x 2),sq_nonneg (q x),no]

theorem critical_on_closure {x : V} (h : x∈closure omega) :
    grad psi x=0 ↔ x∈range gamma := by
  rw [gamma_range,grad_psi]
  constructor
  · intro e
    have a : (q x-1)*x 0=0 := congrFun e 0
    have b : (q x-1)*x 1=0 := congrFun e 1
    have c : 2*x 2=0 := congrFun e 2
    have qp := q_positive_on_closure h
    refine ⟨?_,by linarith only [c]⟩
    by_contra wrong
    have nz : q x-1≠0 := sub_ne_zero.mpr wrong
    have p0 := (mul_eq_zero.mp a).resolve_left nz
    have p1 := (mul_eq_zero.mp b).resolve_left nz
    simp [q,p0,p1] at qp
  · rintro ⟨h,z⟩; simp [h,z]

theorem witness_circle (x : V) :
    (x∈closure omega ∧ grad psi x=0) ↔
      axisNormal ⬝ᵥ (x-0)=0 ∧ (x-0) ⬝ᵥ (x-0)=1 := by
  have coords : (axisNormal ⬝ᵥ (x-0)=0 ∧ (x-0) ⬝ᵥ (x-0)=1) ↔ q x=1 ∧ x 2=0 := by
    simp [axisNormal,dotProduct,Fin.sum_univ_three,q,sq]
    constructor
    · rintro ⟨z,e⟩; exact ⟨by simpa [z] using e,z⟩
    · rintro ⟨e,z⟩; exact ⟨z,by simpa [z] using e⟩
  rw [coords,← gamma_range]
  exact ⟨fun h => (critical_on_closure h.1).mp h.2,fun h => ⟨subset_closure (gamma_inside h),
    (critical_on_closure (subset_closure (gamma_inside h))).mpr h⟩⟩

private theorem normal_hessian (t : ℝ) (v : V) :
    fderiv ℝ (grad psi) (gamma t) v ⬝ᵥ v =
    2*(Real.cos t*v 0+Real.sin t*v 1)^2+2*(v 2)^2 := by
  let x := gamma t
  let g : V → V := fun y => ![(q y-1)*y 0,(q y-1)*y 1,2*y 2]
  have d0 := DFunLike.congr_fun (((q_d x).sub_const 1).mul (proj_d x 0)).fderiv v
  have d1 := DFunLike.congr_fun (((q_d x).sub_const 1).mul (proj_d x 1)).fderiv v
  have d2 := DFunLike.congr_fun ((proj_d x 2).const_mul 2).fderiv v
  have d : DifferentiableAt ℝ g x := differentiableAt_pi.mpr fun i => by
    fin_cases i
    · exact (((q_d x).sub_const 1).mul (proj_d x 0)).differentiableAt
    · exact (((q_d x).sub_const 1).mul (proj_d x 1)).differentiableAt
    · exact ((proj_d x 2).const_mul 2).differentiableAt
  rw [show grad psi=g from funext grad_psi]
  change fderiv ℝ g x v ⬝ᵥ v=_
  have comp (i : Fin 3) : fderiv ℝ (fun y => g y i) x v=(fderiv ℝ g x v) i :=
    DFunLike.congr_fun (((proj_d (g x) i).comp x d.hasFDerivAt).fderiv) v
  simp only [dotProduct,Fin.sum_univ_three,←comp]
  change fderiv ℝ (fun y => (q y-1)*y 0) x v*v 0+
    fderiv ℝ (fun y => (q y-1)*y 1) x v*v 1+fderiv ℝ (fun y : V => 2*y 2) x v*v 2=_
  rw [d0,d1,d2]
  rw [show q x=1 from q_gamma t]
  simp [qLinear,smul_eq_mul,x,gamma]
  ring


theorem witness_normal (t : ℝ) : NormalDefinite psi (gamma t) (deriv gamma t) := by
  left
  intro v nz orth
  change 0 < fderiv ℝ (grad psi) (gamma t) v ⬝ᵥ v
  rw [normal_hessian]
  rw [(gamma_deriv t).deriv] at orth
  simp [dotProduct,Fin.sum_univ_three] at orth
  by_contra! h
  have radial : Real.cos t*v 0+Real.sin t*v 1=0 := by
    nlinarith only [h,sq_nonneg (v 2),sq_nonneg (Real.cos t*v 0+Real.sin t*v 1)]
  have z : v 2=0 := by nlinarith only [h,sq_nonneg (Real.cos t*v 0+Real.sin t*v 1),sq_nonneg (v 2)]
  have det := Real.sin_sq_add_cos_sq t
  apply nz
  ext i; fin_cases i
  · change v 0=0
    linear_combination (Real.cos t)*radial-(Real.sin t)*orth-(v 0)*det
  · change v 1=0
    linear_combination (Real.sin t)*radial+(Real.cos t)*orth-(v 1)*det
  · exact z

#print axioms psi_fderiv
#print axioms grad_psi
#print axioms gamma_param
#print axioms witness_circle
#print axioms witness_normal
end QSR.ControlWitness
