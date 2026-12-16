import QSR.ControlWitnessAxis
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Geometry of the closed Solov'ev control.  The cylindrical change
of radius is performed away from the vertical axis on both compact sets. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.LocalJet QSR.Target Matrix Set Metric Filter
open scoped Topology ContDiff

private theorem smoothQ : ContDiff ℝ ∞ q := by unfold q; fun_prop
private theorem smoothPsi : ContDiff ℝ ∞ psi := by unfold psi q; fun_prop (disch := norm_num)

theorem witness_flux_open : IsOpen omega := isOpen_lt smoothPsi.continuous continuous_const

private def radius (x : V) := Real.sqrt (q x)
private theorem q_nonneg (x : V) : 0≤q x := by unfold q; positivity
private theorem rad_sq (x : V) : radius x ^ 2=q x := Real.sq_sqrt (q_nonneg x)

private def chart (w : ℝ × ℂ) : V :=
  ![Real.sqrt (1+2*w.2.re)*Real.cos w.1,Real.sqrt (1+2*w.2.re)*Real.sin w.1,w.2.im]
private theorem chart_cont : Continuous chart := by
  apply continuous_pi; intro i
  fin_cases i <;> simp [chart] <;> fun_prop

private def params (x : V) : ℝ × ℂ := (Complex.arg ⟨x 0,x 1⟩,⟨(q x-1)/2,x 2⟩)
private theorem params_norm (x : V) : ‖(params x).2‖^2=psi x := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,params,psi,pow_two]
private theorem chart_params (x : V) : chart (params x)=x := by
  let c : ℂ := ⟨x 0,x 1⟩
  have rad : Real.sqrt (1+2*((q x-1)/2))=‖c‖ := by
    rw [show 1+2*((q x-1)/2)=q x by ring,Complex.norm_def]
    congr 1
    simp [q,c,Complex.normSq_apply,pow_two]
  ext i
  fin_cases i
  · change Real.sqrt (1+2*((q x-1)/2))*Real.cos c.arg=x 0
    rw [rad,Complex.norm_mul_cos_arg]
  · change Real.sqrt (1+2*((q x-1)/2))*Real.sin c.arg=x 1
    rw [rad,Complex.norm_mul_sin_arg]
  · rfl

private theorem chart_flux {w : ℝ × ℂ} (h : ‖w.2‖≤1/4) : psi (chart w)=‖w.2‖^2 := by
  have re := (abs_le.mp (Complex.abs_re_le_norm w.2)).1
  have r : 0≤1+2*w.2.re := by linarith
  have hq : q (chart w)=1+2*w.2.re := by
    change (Real.sqrt (1+2*w.2.re)*Real.cos w.1)^2+(Real.sqrt (1+2*w.2.re)*Real.sin w.1)^2=_
    rw [mul_pow,mul_pow,Real.sq_sqrt r,←mul_add,Real.cos_sq_add_sin_sq,mul_one]
  change ((q (chart w)-1)/2)^2+w.2.im^2=_
  rw [hq,Complex.sq_norm,Complex.normSq_apply]
  ring

private def parameterSet : Set (ℝ × ℂ) := (univ : Set ℝ) ×ˢ ball 0 (1/4)

private theorem omega_eq_chart : omega=chart '' parameterSet := by
  ext x
  constructor
  · intro h
    change psi x<1/16 at h
    refine ⟨params x,⟨mem_univ _,?_⟩,chart_params x⟩
    rw [mem_ball,dist_zero_right]
    nlinarith only [params_norm x,h,norm_nonneg (params x).2]
  · rintro ⟨w,hw,rfl⟩
    have bound : ‖w.2‖<1/4 := by simpa only [mem_ball,dist_zero_right] using hw.2
    change psi (chart w)<1/16
    rw [chart_flux bound.le]
    nlinarith only [mul_pos (sub_pos.mpr bound) (show 0<1/4+‖w.2‖ by positivity)]

theorem witness_flux_connected : IsConnected omega := by
  rw [omega_eq_chart]
  exact (isConnected_univ.prod (isConnected_ball (by norm_num : (0:ℝ)<1/4))).image chart chart_cont.continuousOn

theorem omega_closure : closure omega={x | psi x≤1/16} := by
  apply Subset.antisymm (closure_minimal (fun _ h => le_of_lt h) (isClosed_le smoothPsi.continuous continuous_const))
  intro x hx
  change psi x≤1/16 at hx
  change x∈closure omega
  rw [omega_eq_chart]
  apply image_closure_subset_closure_image chart_cont
  refine ⟨params x,?_,chart_params x⟩
  rw [parameterSet,closure_prod_eq,closure_ball (0:ℂ) (by norm_num : (1/4:ℝ)≠0)]
  refine ⟨subset_closure (mem_univ _),?_⟩
  rw [mem_closedBall,dist_zero_right]
  nlinarith only [params_norm x,hx,norm_nonneg (params x).2]

theorem omega_frontier : frontier omega={x | psi x=1/16} := by
  rw [frontier,witness_flux_open.interior_eq,omega_closure]
  ext x
  change (psi x≤1/16 ∧ ¬psi x<1/16) ↔ _
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,not_lt.mpr h.ge⟩⟩

theorem witness_flux_bounds {x : V} (hx : x∈closure omega) :
    1/2≤q x ∧ q x≤3/2 ∧ |x 2|≤1/4 := by
  rw [omega_closure] at hx
  change ((q x-1)/2)^2+(x 2)^2≤1/16 at hx
  constructor
  · nlinarith only [hx,sq_nonneg (x 2)]
  constructor
  · nlinarith only [hx,sq_nonneg (x 2)]
  · rw [abs_le]
    constructor <;> nlinarith only [hx,sq_nonneg ((q x-1)/2)]

private theorem omega_bounded : Bornology.IsBounded omega := by
  apply (isBounded_closedBall (x:=(0:V)) (r:=2)).subset
  intro x hx
  obtain ⟨_,qr,zr⟩ := witness_flux_bounds (subset_closure hx)
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)]
  unfold q at qr
  intro i
  fin_cases i <;> rw [Real.norm_eq_abs]
  · change |x 0|≤2
    rw [abs_le]; constructor <;> nlinarith only [qr,sq_nonneg (x 1)]
  · change |x 1|≤2
    rw [abs_le]; constructor <;> nlinarith only [qr,sq_nonneg (x 0)]
  · change |x 2|≤2
    linarith only [zr]

/-- Planar rescaling sends the model radius r to sqrt(r/2). -/
private def send (x : V) : V :=
  ![x 0 / Real.sqrt (2*radius x),x 1 / Real.sqrt (2*radius x),x 2/4]
private def back (x : V) : V :=
  ![2*radius x*x 0,2*radius x*x 1,4*x 2]

private theorem model_rad {x : V} (hx : x∈modelTorus) : 1≤radius x ∧ radius x≤3 := by
  change (radius x-2)^2+(x 2)^2≤1 at hx
  constructor <;> nlinarith only [hx,sq_nonneg (x 2)]

private theorem qs (x : V) (h : 0<radius x) : q (send x)=radius x/2 := by
  change (x 0/Real.sqrt (2*radius x))^2+(x 1/Real.sqrt (2*radius x))^2=_
  rw [div_pow,div_pow,←add_div,Real.sq_sqrt (by positivity),←show q x=(x 0)^2+(x 1)^2 from rfl,←rad_sq x]
  field_simp; ring

private theorem qb (x : V) : q (back x)=4*(q x)^2 := by
  change (2*radius x*x 0)^2+(2*radius x*x 1)^2=_
  calc
    _ = 4*(radius x)^2*q x := by unfold q; ring
    _ = _ := by rw [rad_sq]; ring

private theorem rb (x : V) : radius (back x)=2*q x := by
  unfold radius; rw [qb,show 4*q x^2=(2*q x)^2 by ring,Real.sqrt_sq (mul_nonneg (by norm_num) (q_nonneg x))]

private theorem model_send {x : V} (hx : x∈modelTorus) : send x ∈ closure omega := by
  have hp : 0<radius x := lt_of_lt_of_le zero_lt_one (model_rad hx).1
  rw [omega_closure]
  change ((q (send x)-1)/2)^2+(x 2/4)^2≤1/16
  rw [qs x hp]
  change (radius x-2)^2+(x 2)^2≤1 at hx
  linarith only [hx]

private theorem target_back {x : V} (hx : x∈closure omega) : back x ∈ modelTorus := by
  change (radius (back x)-2)^2+(4*x 2)^2≤1
  rw [rb]
  rw [omega_closure] at hx
  change ((q x-1)/2)^2+(x 2)^2≤1/16 at hx
  linarith only [hx]

private theorem inv_model {x : V} (hx : x∈modelTorus) : back (send x)=x := by
  have pos : 0<radius x := lt_of_lt_of_le zero_lt_one (model_rad hx).1
  let d := Real.sqrt (2*radius x)
  have dp : 0<d := Real.sqrt_pos.mpr (by positivity)
  have s : 2*radius (send x)=d := by
    have n : 0≤radius (send x) := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ (by positivity : 0≤2*radius (send x)) dp.le).mp
    rw [mul_pow,rad_sq,qs x pos,Real.sq_sqrt (by positivity : 0≤2*radius x)]
    ring
  ext i; fin_cases i
  · change 2*radius (send x)*(x 0/d)=x 0
    rw [s]; field_simp
  · change 2*radius (send x)*(x 1/d)=x 1
    rw [s]; field_simp
  · change 4*(x 2/4)=x 2; ring

private theorem inv_target {x : V} (hx : x∈closure omega) : send (back x)=x := by
  have qpos : 0<q x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (witness_flux_bounds hx).1
  have pos : 0<radius x := Real.sqrt_pos.mpr qpos
  have s : Real.sqrt (2*radius (back x))=2*radius x := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [rb,Real.sq_sqrt (by positivity),mul_pow,rad_sq]; ring
  ext i; fin_cases i
  · change (2*radius x*x 0)/Real.sqrt (2*radius (back x))=x 0
    rw [s]; field_simp
  · change (2*radius x*x 1)/Real.sqrt (2*radius (back x))=x 1
    rw [s]; field_simp
  · change (4*x 2)/4=x 2; ring

theorem witness_closed_torus : SmoothEquivOn modelTorus (closure omega) := by
  let U := {x : V | 0<q x}
  have op : IsOpen U := isOpen_lt continuous_const smoothQ.continuous
  have sr (x : V) (hx : x∈U) : ContDiffAt ℝ ∞ radius x := smoothQ.contDiffAt.sqrt (ne_of_gt hx)
  have ss (x : V) (hx : x∈U) : ContDiffAt ℝ ∞ send x := by
    have rp : 0<radius x := Real.sqrt_pos.mpr hx
    have den := (contDiffAt_const.mul (sr x hx)).sqrt (by positivity : (2:ℝ)*radius x≠0)
    have dp : Real.sqrt (2*radius x) ≠0 := by positivity
    have co (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : V => y j) x := (contDiff_apply ℝ ℝ j).contDiffAt
    apply contDiffAt_pi.mpr; intro i
    fin_cases i
    · exact (co 0).div den dp
    · exact (co 1).div den dp
    · exact (co 2).div_const 4
  have sb (x : V) (hx : x∈U) : ContDiffAt ℝ ∞ back x := by
    have co (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : V => y j) x := (contDiff_apply ℝ ℝ j).contDiffAt
    apply contDiffAt_pi.mpr; intro i
    fin_cases i
    · exact (contDiffAt_const.mul (sr x hx)).mul (co 0)
    · exact (contDiffAt_const.mul (sr x hx)).mul (co 1)
    · exact contDiffAt_const.mul (co 2)
  refine ⟨send,back,⟨U,op,?_,fun x hx => (ss x hx).contDiffWithinAt⟩,
    ⟨U,op,?_,fun x hx => (sb x hx).contDiffWithinAt⟩,fun _ hx => model_send hx,
    fun _ hx => target_back hx,fun _ hx => inv_model hx,fun _ hx => inv_target hx⟩
  · intro x hx
    have h := (model_rad hx).1
    change 0<q x; rw [←rad_sq]
    exact sq_pos_of_pos (lt_of_lt_of_le zero_lt_one h)
  · intro x hx
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (witness_flux_bounds hx).1

/-- A regular defining function for the open sublevel, at every point
of the exact boundary. The compact-domain map uses the same flux value. -/
theorem witness_domain_of_regular_frontier
    (regular : ∀ x∈frontier omega, grad psi x ≠ 0) : Domain omega := by
  refine ⟨witness_flux_open,witness_flux_connected,omega_bounded,?_,witness_closed_torus⟩
  intro x hx
  let ρ : Scalar := fun y => psi y-1/16
  have lev : psi x=1/16 := by simpa only [omega_frontier,mem_setOf_eq] using hx
  refine ⟨ρ,sub_eq_zero.mpr lev,?_,univ,isOpen_univ,mem_univ x,
    (smoothPsi.sub contDiff_const).contDiffOn,fun y _ => ?_⟩
  · intro d
    have dpsi : fderiv ℝ psi x=0 := by simpa only [ρ,fderiv_sub_const] using d
    exact regular x hx (by ext i; simp [grad,dpsi])
  · change psi y<1/16 ↔ psi y-1/16<0
    exact sub_neg.symm

theorem witness_frontier_regular (x : V) (hx : x∈frontier omega) : grad psi x ≠ 0 := by
  intro crit
  have axis := (critical_on_closure (frontier_subset_closure hx)).mp crit
  have inside := gamma_inside axis
  have disj := disjoint_frontier_iff_isOpen.mpr witness_flux_open
  exact Set.disjoint_left.mp disj hx inside

/-- The explicit Solov'ev sublevel satisfies all five fields of Revision 4 Domain. -/
theorem witness_domain : Domain omega := witness_domain_of_regular_frontier witness_frontier_regular

#print axioms witness_frontier_regular
#print axioms witness_domain
#print axioms omega_closure
#print axioms omega_frontier
#print axioms witness_flux_bounds
#print axioms witness_closed_torus
#print axioms witness_domain_of_regular_frontier

end QSR.ControlWitness
