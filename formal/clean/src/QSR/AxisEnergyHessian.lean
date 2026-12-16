import QSR.ProfileCurrent

/-! Recover the axial current from transverse second variations of physical scalars. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Current QSR.AxisHessian QSR.Rotation Matrix Set Filter
open scoped Topology ContDiff

private theorem hessian_of_cross {F G : Field} {s : Scalar} {x : V}
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (eqn : (fun y => F y ×₃ G y) =ᶠ[𝓝 x] grad s) (v : V) :
    fderiv ℝ (grad s) x v = F x ×₃ fderiv ℝ G x v + fderiv ℝ F x v ×₃ G x := by
  rw [← eqn.fderiv_eq]
  change fderiv ℝ (fun y => crossCLM (F y) (G y)) x v = _
  rw [crossCLM.fderiv_of_bilinear hf hg]
  rfl

/-- On the original axis, the measured Hessians in every direction determine
both the sign and magnitude of the parallel current. No scalar profiles or
regularity of profile representatives are assumed. -/
theorem axis_physical_hessian_identity {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (axis : grad ψ x = 0) :
    let r := (B x ⬝ᵥ u x) / (B x ⬝ᵥ B x)
    let k := (B x ⬝ᵥ current B x) / (B x ⬝ᵥ B x)
    u x = r • B x ∧ current B x = k • B x ∧ ∀ v,
      fderiv ℝ (grad (fun y => u y ⬝ᵥ B y)) x v + r • fderiv ℝ (grad p) x v =
        (-k) • fderiv ℝ (grad ψ) x v := by
  obtain ⟨_,_,hin,crit,_⟩ := hq.flux.axis
  have inside := hin ((crit _ hx).mp axis)
  have near := ho.isOpen.mem_nhds inside
  have nz := he.nonzero x hx
  have par (y : V) (e : B x ×₃ y = 0) : y = ((B x ⬝ᵥ y)/(B x ⬝ᵥ B x)) • B x := by
    have nl : ¬ LinearIndependent ℝ ![B x,y] := fun h => (crossProduct_ne_zero_iff_linearIndependent.mpr h) e
    rw [LinearIndependent.pair_iff' nz] at nl
    push_neg at nl
    obtain ⟨q,h⟩ := nl
    rw [← h, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (dotProduct_self_eq_zero.not.mpr nz)]
  have upar := par _ ((hq.crossEq x inside).trans axis)
  have fj : current B x ×₃ B x = 0 := (he.force x inside).trans
    (axis_pressure_gradient_zero ho he.smoothP hq.flux hx axis)
  have jpar := par _ (by rw [← cross_anticomm (current B x) (B x),fj,neg_zero])
  refine ⟨upar,jpar, fun v => ?_⟩
  have sb := smoothAt_of_near he.smoothB hx
  have db := sb.differentiableAt (by simp)
  have du := (smoothAt_of_near hq.smoothU hx).differentiableAt (by simp)
  have dj := (current_smoothAt sb).differentiableAt (by simp)
  have hψ := hessian_of_cross db du (s := ψ) (by filter_upwards [near] with y hy using hq.crossEq y hy) v
  have hp := hessian_of_cross dj db (s := p) (by filter_upwards [near] with y hy using he.force y hy) v
  have hc := hessian_of_cross du dj (s := fun y => u y ⬝ᵥ B y) (by
    filter_upwards [near] with y hy
    rw [← cross_anticomm (current B y) (u y)]
    exact neg_eq_of_add_eq_zero_right (hq.covectorEq y hy)) v
  rw [hc,hp,hψ]
  generalize hr : (B x ⬝ᵥ u x)/(B x ⬝ᵥ B x) = r at upar ⊢
  generalize hk : (B x ⬝ᵥ current B x)/(B x ⬝ᵥ B x) = k at jpar ⊢
  rw [upar,jpar]
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- One pair of constants controls the entire physical axis and every
transverse second variation of the pressure and the scalar product. -/
theorem axis_uniform_energy_hessian {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ r k : ℝ, r ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      u x = r • B x ∧ current B x = k • B x ∧ ∀ v,
      fderiv ℝ (grad (fun y => u y ⬝ᵥ B y)) x v + r • fderiv ℝ (grad p) x v =
        (-k) • fderiv ℝ (grad ψ) x v := by
  obtain ⟨γ,hγ,hin,crit,definite⟩ := hq.flux.axis
  have cl (s : ℝ) := subset_closure (hin (mem_range_self s))
  have z (s : ℝ) := (crit _ (cl s)).mpr (mem_range_self s)
  have tangent := flux_axis_tangency ho he hq.flux hγ hin z definite
  obtain ⟨r,_,rn,_,geom⟩ := strongQS_axis_geometry ho he hq
  let k := (B (γ 0) ⬝ᵥ current B (γ 0))/(B (γ 0) ⬝ᵥ B (γ 0))
  have j0 := (axis_physical_hessian_identity ho he hq (cl 0) (z 0)).2.1
  refine ⟨r,k,rn,?_⟩
  intro x hx hz
  obtain ⟨t,rfl⟩ := (crit _ hx).mp hz
  have up := (geom _ hx hz).1
  have jp := current_multiple_propagates ho he hγ hin tangent (k := k) (t := t) j0
  refine ⟨up,jp,?_⟩
  have h := (axis_physical_hessian_identity ho he hq hx hz).2.2
  have nz := dotProduct_self_eq_zero.not.mpr (he.nonzero _ hx)
  simpa only [up,jp,dotProduct_smul,smul_eq_mul,mul_div_cancel_right₀ _ nz] using h

/-- A single vanishing weighted second variation in a direction with nonzero
flux second variation excludes all Killing outputs for an actual input. -/
theorem axis_hessian_cancellation_refutes_ConjectureA {Ω : Set V} {B u : Field}
    {p ψ : Scalar} {x v : V} (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p ψ u) (hx : x ∈ closure Ω) (axis : grad ψ x = 0)
    (transverse : v ⬝ᵥ fderiv ℝ (grad ψ) x v ≠ 0)
    (cancel : v ⬝ᵥ (fderiv ℝ (grad (fun y => u y ⬝ᵥ B y)) x v +
      ((B x ⬝ᵥ u x)/(B x ⬝ᵥ B x)) • fderiv ℝ (grad p) x v) = 0) : ¬ ConjectureA := by
  obtain ⟨_,par,h⟩ := axis_physical_hessian_identity ho he hq hx axis
  rw [h v,dotProduct_smul,smul_eq_mul] at cancel
  have k := neg_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right transverse)
  apply axis_current_zero_refutes_ConjectureA ho he hq hx axis
  change current B x = 0
  rw [par,k,zero_smul]

#print axioms axis_uniform_energy_hessian
#print axioms axis_physical_hessian_identity
#print axioms axis_hessian_cancellation_refutes_ConjectureA
end QSR.Target
