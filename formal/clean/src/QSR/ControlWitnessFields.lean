import QSR.ControlWitnessData
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Regularity and physical field equations for the Cartesian Solov'ev control. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.Target QSR.LocalJet Matrix Set Filter
open scoped Topology ContDiff

private theorem coord_analytic (i : Fin 3) (x : V) : AnalyticAt ℝ (fun y : V => y i) x :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt x

private theorem q_analytic (x : V) : AnalyticAt ℝ q x :=
  ((coord_analytic 0 x).pow 2).add ((coord_analytic 1 x).pow 2)

private theorem psi_analytic (x : V) : AnalyticAt ℝ psi x :=
  ((((q_analytic x).sub analyticAt_const).div analyticAt_const (by norm_num : (2:ℝ)≠0)).pow 2).add ((coord_analytic 2 x).pow 2)

private def patch := {x : V | 0<q x ∧ 0<1-4*psi x}

private theorem patch_open : IsOpen patch := by
  have cq := continuous_iff_continuousAt.mpr fun x => (q_analytic x).continuousAt
  have cp := continuous_iff_continuousAt.mpr fun x => (psi_analytic x).continuousAt
  exact (isOpen_lt continuous_const cq).inter (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul cp)))

private theorem patch_contains : closure omega ⊆ patch := by
  have cp := continuous_iff_continuousAt.mpr fun x => (psi_analytic x).continuousAt
  have bound : closure omega ⊆ {x | psi x≤1/16} := closure_minimal (fun x hx => (show psi x<1/16 from hx).le) (isClosed_le cp continuous_const)
  intro x hx
  have h : psi x≤1/16 := bound hx
  refine ⟨?_,by linarith only [h]⟩
  have nn : 0≤q x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply lt_of_le_of_ne nn
  intro e
  have data := h
  unfold psi at data
  rw [←e] at data
  nlinarith only [data,sq_nonneg (x 2)]

private theorem F_analytic {x : V} (hx : x∈patch) : AnalyticAt ℝ toroidal x := by
  let f : Scalar := fun y => 1-4*psi y
  have an : AnalyticAt ℝ f x := analyticAt_const.sub (analyticAt_const.mul (psi_analytic x))
  have pos : 0<f x := hx.2
  have logHalf : AnalyticAt ℝ (fun y => Real.log (f y)/2) x :=
    ((analyticAt_log pos).comp an).div analyticAt_const (by norm_num : (2:ℝ)≠0)
  apply logHalf.rexp.congr
  filter_upwards [an.continuousAt.eventually (Ioi_mem_nhds pos)] with y hy
  change Real.exp (Real.log (f y)/2)=Real.sqrt (f y)
  rw [Real.exp_half,Real.exp_log hy]

private theorem B_analytic_on_patch {x : V} (hx : x∈patch) : AnalyticAt ℝ B x := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (((analyticAt_const.mul (coord_analytic 2 x)).mul (coord_analytic 0 x)).sub
      ((F_analytic hx).mul (coord_analytic 1 x))).div (q_analytic x) hx.1.ne'
  · exact (((analyticAt_const.mul (coord_analytic 2 x)).mul (coord_analytic 1 x)).add
      ((F_analytic hx).mul (coord_analytic 0 x))).div (q_analytic x) hx.1.ne'
  · exact analyticAt_const.sub (q_analytic x)

theorem witness_analytic_B : AnalyticOnNhd ℝ B omega :=
  fun _ hx => B_analytic_on_patch (patch_contains (subset_closure hx))

theorem witness_fields_smooth : SmoothNear (closure omega) B ∧ SmoothNear (closure omega) p ∧
    SmoothNear (closure omega) psi ∧ SmoothNear (closure omega) u := by
  refine ⟨⟨patch,patch_open,patch_contains,fun x hx => (B_analytic_on_patch hx).contDiffAt.contDiffWithinAt⟩,
    ⟨univ,isOpen_univ,subset_univ _,fun x _ => ?_⟩,
    ⟨univ,isOpen_univ,subset_univ _,fun x _ => (psi_analytic x).contDiffAt.contDiffWithinAt⟩,?_⟩
  · exact (analyticAt_const.mul (psi_analytic x)).contDiffAt.contDiffWithinAt
  · refine ⟨univ,isOpen_univ,subset_univ _,fun x _ => ?_⟩
    have au : AnalyticAt ℝ u x := by
      apply analyticAt_pi_iff.mpr; intro i; fin_cases i
      · exact (coord_analytic 1 x).neg
      · exact coord_analytic 0 x
      · exact analyticAt_const
    exact au.contDiffAt.contDiffWithinAt

private def line (x v : V) (s : ℝ) : V := x+s • v
private def D (f : Scalar) (x v : V) (a : ℝ) := HasDerivAt (fun t => f (line x v t)) a 0

private theorem component_D (x v : V) (i : Fin 3) : D (fun y => y i) x v (v i) := by
  simpa [D,line] using (((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i))

private theorem D_eval {f : Scalar} {x v : V} {a : ℝ} (df : DifferentiableAt ℝ f x) (d : D f x v a) :
    fderiv ℝ f x v=a := by
  have dx : HasDerivAt (line x v) v 0 := by
    change HasDerivAt (fun t : ℝ => x+t • v) v 0
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add x
  have eq : line x v 0=x := by simp [line]
  have hf : HasFDerivAt f (fderiv ℝ f x) (line x v 0) := eq.symm ▸ df.hasFDerivAt
  exact (hf.comp_hasDerivAt 0 dx).unique d

private def dq (x v : V) := 2*(x 0*v 0+x 1*v 1)
private def dpsi (x v : V) := (q x-1)*(x 0*v 0+x 1*v 1)+2*x 2*v 2
private def dF (x v : V) := -2*dpsi x v/toroidal x

private theorem q_D (x v : V) : D q x v (dq x v) := by
  have h := ((component_D x v 0).pow 2).add ((component_D x v 1).pow 2)
  unfold D
  convert h using 1
  simp [line,dq]; ring

private theorem psi_D (x v : V) : D psi x v (dpsi x v) := by
  have h := ((((q_D x v).sub_const 1).div_const 2).pow 2).add ((component_D x v 2).pow 2)
  unfold D
  convert h using 1
  simp [line,dpsi,dq]; ring_nf; simp

private theorem F_D {x : V} (hx : x∈patch) (v : V) : D toroidal x v (dF x v) := by
  have d := ((psi_D x v).const_mul 4).const_sub 1
  have pos : (fun s => 1-4*psi (line x v s)) 0≠0 := by simpa [line] using hx.2.ne'
  have h := d.sqrt pos
  unfold D
  convert h using 1
  simp [line,dF,toroidal]; ring

private def dB (x v : V) : V :=
  ![((2*v 2*x 0+2*x 2*v 0-(dF x v*x 1+toroidal x*v 1))*q x -
      (2*x 2*x 0-toroidal x*x 1)*dq x v)/(q x)^2,
    ((2*v 2*x 1+2*x 2*v 1+(dF x v*x 0+toroidal x*v 0))*q x -
      (2*x 2*x 1+toroidal x*x 0)*dq x v)/(q x)^2, -dq x v]

private theorem B_D {x : V} (hx : x∈patch) (v : V) (i : Fin 3) :
    D (fun y => B y i) x v (dB x v i) := by
  have cc := component_D x v
  have dqv := q_D x v
  have df := F_D hx v
  have hq : q (line x v 0) ≠ 0 := by simpa [line] using hx.1.ne'
  fin_cases i
  · have h := ((((cc 2).const_mul 2).mul (cc 0)).sub (df.mul (cc 1))).div dqv hq
    change HasDerivAt _ _ 0
    convert h using 1
    simp [dB,line]
  · have h := ((((cc 2).const_mul 2).mul (cc 1)).add (df.mul (cc 0))).div dqv hq
    change HasDerivAt _ _ 0
    convert h using 1
    simp [dB,line]
  · exact dqv.const_sub 1

private theorem B_jet {x : V} (hx : x∈patch) (i j : Fin 3) :
    fieldJet B x i j = dB x (basisVec i) j := by
  have z := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x
    (B_analytic_on_patch hx).differentiableAt.hasFDerivAt
  have eq := D_eval z.differentiableAt (B_D hx (basisVec i) j)
  rw [z.fderiv] at eq
  exact eq

private def J (x : V) : V :=
  ![4*x 2*x 0/(q x*toroidal x)-(2/q x+2)*x 1,
    4*x 2*x 1/(q x*toroidal x)+(2/q x+2)*x 0,
    -2*(q x-1)/toroidal x]

@[local simp] private theorem at0 (x y z : ℝ) : ![x,y,z] (0:Fin 3)=x := rfl
@[local simp] private theorem at1 (x y z : ℝ) : ![x,y,z] (1:Fin 3)=y := rfl
@[local simp] private theorem at2 (x y z : ℝ) : ![x,y,z] (2:Fin 3)=z := rfl

private theorem B_div {x : V} (hx : x∈patch) : (fieldJet B x).trace=0 := by
  have hq:=hx.1.ne'
  have hf : toroidal x ≠ 0 := (Real.sqrt_pos.2 hx.2).ne'
  have n01 : (0:Fin 3)≠1 := by decide
  have n02 : (0:Fin 3)≠2 := by decide
  have n12 : (1:Fin 3)≠2 := by decide
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,B_jet hx]
  norm_num [dB,dF,dpsi,dq,basisVec,Pi.single_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm]
  field_simp [hq,hf]
  simp only [q]; ring

private theorem B_curl {x : V} (hx : x∈patch) : curl (fieldJet B x)=J x := by
  have hq:=hx.1.ne'
  have hf : toroidal x ≠ 0 := (Real.sqrt_pos.2 hx.2).ne'
  have n01 : (0:Fin 3)≠1 := by decide
  have n02 : (0:Fin 3)≠2 := by decide
  have n12 : (1:Fin 3)≠2 := by decide
  ext i
  fin_cases i <;> norm_num [curl,J,B_jet hx,dB,dF,dpsi,dq,basisVec,Pi.single_apply,n01,n02,n12,n01.symm,n02.symm,n12.symm]
  all_goals
    field_simp [hq,hf]
    simp only [q]
    ring

private theorem flux_derivative (x : V) : grad psi x= ![(q x-1)*x 0,(q x-1)*x 1,2*x 2] := by
  ext i; change fderiv ℝ psi x (basisVec i)=_
  rw [D_eval (psi_analytic x).differentiableAt (psi_D x (basisVec i))]
  fin_cases i <;> simp [dpsi,basisVec,Pi.single_apply]

private theorem F_grad {x : V} (hx : x∈patch) : grad toroidal x = (-2/toroidal x) • grad psi x := by
  ext i; change fderiv ℝ toroidal x (basisVec i)=_
  rw [D_eval (F_analytic hx).differentiableAt (F_D hx (basisVec i))]
  change -2*dpsi x (basisVec i)/toroidal x = (-2/toroidal x)*fderiv ℝ psi x (basisVec i)
  rw [D_eval (psi_analytic x).differentiableAt (psi_D x (basisVec i))]
  ring

private theorem p_grad (x : V) : grad p x = (-2:ℝ) • grad psi x := by
  ext i
  change fderiv ℝ (fun y => -2*psi y) x (basisVec i) = _
  rw [((psi_analytic x).differentiableAt.hasFDerivAt.const_mul (-2)).fderiv]
  rfl

private theorem dot_uB {x : V} (hx : x∈patch) : u x ⬝ᵥ B x=toroidal x := by
  have hq:=hx.1.ne'
  simp [u,B,dotProduct,Fin.sum_univ_three]
  field_simp [hq]
  simp only [q]; ring

private theorem u_jet (x : V) (i j : Fin 3) : fieldJet u x i j = u (basisVec i) j := by
  let U : V →L[ℝ] V := ContinuousLinearMap.pi (fun k : Fin 3 =>
    ![-(ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ),ContinuousLinearMap.proj 0,0] k)
  have eq : (U : V → V) = u := by
    ext y k; fin_cases k <;> rfl
  rw [← eq]
  change fderiv ℝ U x (basisVec i) j = _
  rw [U.hasFDerivAt.fderiv]

/-- The ambient divergence, force balance, nonvanishing, tangency to the flux,
and both strong-QS vector equations on the physical closed set. -/
theorem witness_field_identities (x : V) (hx : x∈closure omega) :
    (fieldJet B x).trace=0 ∧ curl (fieldJet B x) ×₃ B x=grad p x ∧
    B x≠0 ∧ B x ⬝ᵥ grad psi x=0 ∧ (fieldJet u x).trace=0 ∧
    B x ×₃ u x=grad psi x ∧ curl (fieldJet B x) ×₃ u x+grad (fun y => u y ⬝ᵥ B y) x=0 := by
  have mem := patch_contains hx
  have hq := mem.1.ne'
  have hf : toroidal x ≠ 0 := (Real.sqrt_pos.2 mem.2).ne'
  have crossEq : B x ×₃ u x=grad psi x := by
    rw [flux_derivative]; ext i
    fin_cases i <;> simp [cross_apply,B,u] <;> (try field_simp [hq]) <;> (try simp only [q]) <;> ring
  refine ⟨B_div mem,?_,?_,?_,?_,crossEq,?_⟩
  · rw [B_curl mem,p_grad,flux_derivative]
    ext i
    fin_cases i <;> simp [cross_apply,B,J] <;> (try field_simp [hq,hf]) <;> (try simp only [q]) <;> ring
  · intro z; apply hf
    rw [← dot_uB mem,z,dotProduct_zero]
  · rw [←crossEq,dot_self_cross]
  · simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three,u_jet,u,basisVec,Pi.single_apply]
  · have germ : (fun y => u y ⬝ᵥ B y)=ᶠ[𝓝 x] toroidal := by
      filter_upwards [patch_open.mem_nhds mem] with y hy
      exact dot_uB hy
    have gf : grad (fun y => u y ⬝ᵥ B y) x= grad toroidal x :=
      congrArg (fun L : V →L[ℝ] ℝ => fun i => L (basisVec i)) (germ.fderiv_eq (𝕜:=ℝ))
    rw [gf,F_grad mem,B_curl mem,flux_derivative]
    ext i
    fin_cases i <;> simp [cross_apply,J,u] <;> (try field_simp [hq,hf]) <;> (try simp only [q]) <;> ring

#print axioms witness_fields_smooth
#print axioms witness_analytic_B
#print axioms witness_field_identities
end QSR.ControlWitness
