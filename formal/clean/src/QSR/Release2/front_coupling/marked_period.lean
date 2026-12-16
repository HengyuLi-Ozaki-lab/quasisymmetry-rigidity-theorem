import QSR.Release2.front_coupling.marked_rotation

/-! Actual period of a rigid Killing orbit, in the normalization of its generator. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation Matrix Set Filter
open scoped Topology ContDiff

private theorem double_cross (a v : V) :
    a ×₃ (a ×₃ v)=(a ⬝ᵥ v) • a-(a ⬝ᵥ a) • v := by
  funext i
  fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

/-- Rodrigues formula for the actual exponential, without choosing a unit axis. -/
theorem turn_rodrigues (a v : V) (nonzero : a≠0) (t : ℝ) :
    let c := Real.sqrt (a ⬝ᵥ a)
    let par := ((a ⬝ᵥ v)/(a ⬝ᵥ a)) • a
    tokamakTurn a t v=par+Real.cos (c*t) • (v-par)+Real.sin (c*t) • (c⁻¹ • (a ×₃ v)) := by
  let c := Real.sqrt (a ⬝ᵥ a)
  have apos : 0<a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr nonzero))
  have cp : 0<c := Real.sqrt_pos.mpr apos
  have c2 : c^2=a ⬝ᵥ a := Real.sq_sqrt apos.le
  let par := ((a ⬝ᵥ v)/(a ⬝ᵥ a)) • a
  let w := v-par
  let h := c⁻¹ • (a ×₃ v)
  let path := fun s : ℝ => par+Real.cos (c*s) • w+Real.sin (c*s) • h
  have ax : a ×₃ par=0 := by simp [par]
  have turn_w : a ×₃ w=c • h := by simp [w,h,map_sub,ax,smul_smul,cp.ne']
  have turn_h : a ×₃ h=(-c) • w := by
    simp only [h,LinearMap.map_smul, double_cross, w, par]
    funext j
    change c⁻¹*((a ⬝ᵥ v)*a j-(a ⬝ᵥ a)*v j)=(-c)*(v j-((a ⬝ᵥ v)/(a ⬝ᵥ a))*a j)
    rw [←c2]
    field_simp [cp.ne']
    ring
  have d (s : ℝ) : HasDerivAt path (a ×₃ path s) s := by
    have lin := (hasDerivAt_id s).const_mul c
    have der := ((lin.cos.smul_const w).const_add par).add (lin.sin.smul_const h)
    convert der using 1
    simp only [path,map_add,LinearMap.map_smul,ax,zero_add,turn_w,turn_h,smul_smul]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq,mul_one]
    ring
  have p0 : path 0=v := by simp [path,w]
  have formula (s : ℝ) : tokamakTurn a s v=path s := by
    simpa only [p0] using (tokamakTurn_of_trajectory convex_univ (mem_univ 0) (fun q _ => d q) (mem_univ s)).symm
  exact formula t

/-- One full turn for an unnormalised angular vector. -/
theorem turn_period (a : V) (nonzero : a≠0) :
    0<2*Real.pi/Real.sqrt (a ⬝ᵥ a) ∧ Function.Periodic (tokamakTurn a) (2*Real.pi/Real.sqrt (a ⬝ᵥ a)) := by
  let c := Real.sqrt (a ⬝ᵥ a)
  have apos : 0<a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr nonzero))
  have cp : 0<c := Real.sqrt_pos.mpr apos
  refine ⟨div_pos (mul_pos (by norm_num) Real.pi_pos) cp,?_⟩
  intro t
  apply ContinuousLinearMap.ext
  intro v
  rw [turn_rodrigues a v nonzero,turn_rodrigues a v nonzero]
  have angle : c*(t+2*Real.pi/c)=c*t+2*Real.pi := by field_simp [cp.ne']; ring
  rw [angle,Real.cos_add_two_pi,Real.sin_add_two_pi]

#print axioms turn_rodrigues
#print axioms turn_period
end QSR.FrontMark
