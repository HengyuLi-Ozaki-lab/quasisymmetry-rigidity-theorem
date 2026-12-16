import QSR.RankNecessity
import QSR.FluxTangentContact

/-! The flux covector in the two intrinsic strength coordinates. -/
noncomputable section
namespace QSR.GermFlux
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.VacuumRank Matrix Set Filter
open scoped Topology ContDiff

private theorem triple (b h g : V) :
    b ×₃ (h ×₃ g) = (b ⬝ᵥ g) • h - (b ⬝ᵥ h) • g := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The polynomial identity version of u=C Y does not divide by Delta. -/
theorem generator_numerator {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    delta B x • u x = (B x ⬝ᵥ u x) • numerator B x := by
  have hu := generator_invariants ho he hq hx
  have cross : u x ×₃ numerator B x = 0 := by
    rw [numerator, triple, eval_grad, eval_grad, hu.1, hu.2.1]
    simp
  have h := triple (B x) (u x) (numerator B x)
  rw [cross, map_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Recover the actual gradient of the original flux without dividing by
either a flux derivative or the numerator determinant. -/
theorem flux_covector {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    delta B x • grad ψ x = (B x ⬝ᵥ u x) •
      (secondAlong B x • grad (strength B) x - alongB B x • grad (alongB B) x) := by
  have prod := congrArg (fun v : V => B x ×₃ v) (generator_numerator ho he hq hx)
  simp only [map_smul, hq.crossEq x hx] at prod
  rw [prod, numerator, triple, eval_grad, eval_grad]
  rfl

private theorem grad_diff {f : Scalar} {x : V} (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (grad f) x :=
  coordGradient.differentiableAt.comp x ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))

/-- At a physical critical point the two center coordinates and their first
magnetic derivatives have the expected stationary values. -/
theorem axis_observations {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    alongB B x = 0 ∧ secondAlong B x = 0 ∧ B x ⬝ᵥ u x ≠ 0 := by
  obtain ⟨c,H,cn,Hpos,geom⟩ := strongQS_axis_geometry ho he hq
  obtain ⟨eq,hB,orth,an⟩ := geom x (subset_closure hx) hz
  have hu := generator_invariants ho he hq hx
  rw [eq, map_smul] at hu
  have gz : alongB B x = 0 := (mul_eq_zero.mp hu.1).resolve_left cn
  have ug := hu.2.1
  rw [map_smul] at ug
  exact ⟨gz, (mul_eq_zero.mp ug).resolve_left cn, by
    rw [eq, dotProduct_smul, hB]; exact mul_ne_zero cn Hpos.ne'⟩

/-- Differentiating the physical covector recovers the full ambient Hessian
at the axis, including its mixed terms. All derivatives are of the true B. -/
theorem axis_flux_hessian {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) (v : V) :
    delta B x • fderiv ℝ (grad ψ) x v = (B x ⬝ᵥ u x) •
      ((fderiv ℝ (secondAlong B) x v) • grad (strength B) x -
        (fderiv ℝ (alongB B) x v) • grad (alongB B) x) := by
  obtain ⟨gz,wz,_⟩ := axis_observations ho he hq hx hz
  have hcl := subset_closure hx
  have hb := smoothAt_of_near he.smoothB hcl
  have hu := smoothAt_of_near hq.smoothU hcl
  obtain ⟨hh,hg,hw,_,hD⟩ := data_smooth hb
  have hc : DifferentiableAt ℝ (fun y => B y ⬝ᵥ u y) x :=
    (dotCLM.differentiableAt.comp x (hb.differentiableAt (by simp))).clm_apply
      (hu.differentiableAt (by simp))
  have hψ := grad_diff (smoothAt_of_near hq.flux.smoothFlux hcl)
  have near : (fun y => delta B y • grad ψ y) =ᶠ[𝓝 x]
      (fun y => (B y ⬝ᵥ u y) • (secondAlong B y • grad (strength B) y -
        alongB B y • grad (alongB B) y)) := by
    filter_upwards [ho.isOpen.mem_nhds hx] with y hy using flux_covector ho he hq hy
  have wd := hw.differentiableAt (by simp)
  have gd := hg.differentiableAt (by simp)
  have hright := (wd.smul (grad_diff hh)).sub (gd.smul (grad_diff hg))
  have eq := DFunLike.congr_fun (near.fderiv_eq (𝕜 := ℝ)) v
  simp only [fderiv_smul (hD.differentiableAt (by simp)) hψ, fderiv_smul hc hright,
    fderiv_sub (wd.smul (grad_diff hh)) (gd.smul (grad_diff hg)),
    fderiv_smul wd (grad_diff hh), fderiv_smul gd (grad_diff hg),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    hz, gz, wz, smul_zero, zero_smul, sub_zero, add_zero, zero_add] at eq
  exact eq

/-- The restoring derivative in the first strength coordinate is strictly
negative at every genuine magnetic axis point, for either sign of flux. -/
theorem axis_restoring_sign {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    fderiv ℝ (secondAlong B) x (grad (alongB B) x ×₃ B x) / delta B x < 0 := by
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  obtain ⟨s,rfl⟩ := (crit x (subset_closure hx)).mp hz
  let x := γ s
  have hn := strongQS_axis_rank ho he hq (subset_closure hx) hz
  have cn := (axis_observations ho he hq hx hz).2.2
  let a := grad (strength B) x
  let b := grad (alongB B) x
  let v := b ×₃ B x
  let z := B x ×₃ a
  let d := delta B x
  let c := B x ⬝ᵥ u x
  change d ≠ 0 at hn
  change c ≠ 0 at cn
  have av : a ⬝ᵥ v = d := (triple_product_permutation _ _ _).symm
  have bz : b ⬝ᵥ z = d := triple_product_permutation _ _ _
  have bv : b ⬝ᵥ v = 0 := dot_self_cross _ _
  have az : a ⬝ᵥ z = 0 := dot_cross_self _ _
  have vn : v ≠ 0 := fun h => hn (by simpa [h] using av.symm)
  have zn : z ≠ 0 := fun h => hn (by simpa [h] using bz.symm)
  have allzero (t : ℝ) : grad ψ (γ t) = 0 :=
    (crit _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  obtain ⟨k,hk⟩ := flux_axis_tangency ho he hq.flux hγ hin allzero hd s
  change B x = k • deriv γ s at hk
  have kn : k ≠ 0 := fun h => he.nonzero x (subset_closure hx) (by simp [hk,h])
  have ort (y : V) (hy : B x ⬝ᵥ y = 0) : deriv γ s ⬝ᵥ y = 0 := by
    rw [hk, smul_dotProduct, smul_eq_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left kn
  have vorth := ort v (dot_cross_self _ _)
  have zorth := ort z (dot_self_cross _ _)
  let Q := fun t : V => fderiv ℝ (grad ψ) x t ⬝ᵥ t
  have pos : 0 < Q v * Q z := by
    rcases hd s with hp | hm
    · exact mul_pos (hp v vn vorth) (hp z zn zorth)
    · exact mul_pos_of_neg_of_neg (hm v vn vorth) (hm z zn zorth)
  have row (t : V) : d * Q t = c * (fderiv ℝ (secondAlong B) x t * (a ⬝ᵥ t) -
      (b ⬝ᵥ t) * (b ⬝ᵥ t)) := by
    have hr := congrArg (fun y : V => y ⬝ᵥ t) (axis_flux_hessian ho he hq hx hz t)
    simp only [smul_dotProduct, smul_eq_mul, sub_dotProduct] at hr
    rw [← eval_grad (alongB B), dotProduct_comm t] at hr
    exact hr
  have qv := row v
  have qz := row z
  rw [av,bv] at qv
  rw [az,bz] at qz
  have ev : Q v = c * fderiv ℝ (secondAlong B) x v := by
    apply mul_left_cancel₀ hn
    linear_combination qv
  have ez : Q z = -(c*d) := by
    apply mul_left_cancel₀ hn
    linear_combination qz
  rw [ev,ez] at pos
  have prod : fderiv ℝ (secondAlong B) x v * d < 0 := by
    by_contra! bad
    nlinarith [mul_nonneg (sq_nonneg c) bad]
  change fderiv ℝ (secondAlong B) x v / d < 0
  rw [← div_mul_cancel₀ (fderiv ℝ (secondAlong B) x v) hn] at prod
  by_contra! bad
  nlinarith [mul_nonneg bad (sq_nonneg d)]

/-- The linearized second magnetic derivative has a single negative
coefficient in the actual Cartesian strength coordinate, with no
component in the other two directions. -/
theorem axis_strength_linearization {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    ∃ k : ℝ, k < 0 ∧ fderiv ℝ (secondAlong B) x = k • fderiv ℝ (strength B) x := by
  let v := grad (alongB B) x ×₃ B x
  let d := delta B x
  let k := fderiv ℝ (secondAlong B) x v / d
  have dn : d ≠ 0 := strongQS_axis_rank ho he hq (subset_closure hx) hz
  have cn := (axis_observations ho he hq hx hz).2.2
  have reg := smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)
  have dv : fderiv ℝ (strength B) x v = d := by
    rw [← eval_grad, dotProduct_comm]
    exact (triple_product_permutation _ _ _).symm
  refine ⟨k,axis_restoring_sign ho he hq hx hz, ?_⟩
  ext t
  change fderiv ℝ (secondAlong B) x t = k * fderiv ℝ (strength B) x t
  have row (a b : V) : delta B x * (fderiv ℝ (grad ψ) x a ⬝ᵥ b) =
      (B x ⬝ᵥ u x) * (fderiv ℝ (secondAlong B) x a * fderiv ℝ (strength B) x b -
        fderiv ℝ (alongB B) x a * fderiv ℝ (alongB B) x b) := by
    have e := congrArg (fun y : V => y ⬝ᵥ b) (axis_flux_hessian ho he hq hx hz a)
    simp only [smul_dotProduct, smul_eq_mul, sub_dotProduct] at e
    rw [dotProduct_comm (grad (strength B) x), dotProduct_comm (grad (alongB B) x), eval_grad, eval_grad] at e
    exact e
  have eq := (row t v).symm.trans ((congrArg (delta B x * ·) (hess_direction reg v t)).trans (row v t))
  have obs := mul_left_cancel₀ cn eq
  rw [dv] at obs
  dsimp [k]
  field_simp
  linear_combination obs

/-- The restoring constant is common to the entire original critical set.
No choice of magnetic time or parametrization occurs in the conclusion. -/
theorem axis_uniform_frequency {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ k : ℝ, k < 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      fderiv ℝ (secondAlong B) x = k • fderiv ℝ (strength B) x := by
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  have hz (s : ℝ) : grad ψ (γ s) = 0 :=
    (crit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  obtain ⟨k,neg,base⟩ := axis_strength_linearization ho he hq (hin (mem_range_self 0)) (hz 0)
  let f : Scalar := fun y => secondAlong B y - k * strength B y
  have reg (y : V) (hy : y ∈ Ω) := data_smooth (smoothAt_of_near he.smoothB (subset_closure hy))
  have df (y : V) (hy : y ∈ Ω) : fderiv ℝ f y =
      fderiv ℝ (secondAlong B) y - k • fderiv ℝ (strength B) y := by
    have rw' := (reg y hy).2.2.1.differentiableAt (by simp)
    have rh := (reg y hy).1.differentiableAt (by simp)
    exact (rw'.hasFDerivAt.sub (rh.hasFDerivAt.const_mul k)).fderiv
  have smooth (y : V) (hy : y ∈ Ω) : ContDiffAt ℝ 2 f y :=
    ((reg y hy).2.2.1.sub (contDiffAt_const.mul (reg y hy).1)).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have inv (y : V) (hy : y ∈ Ω) : fderiv ℝ f y (u y) = 0 := by
    obtain ⟨hh,_,hw,_⟩ := generator_invariants ho he hq hy
    simp [df y hy,hh,hw]
  have basezero : grad f (γ 0) = 0 := by
    funext j
    simp [grad, df _ (hin (mem_range_self 0)), base]
  have prop := axis_invariant_critical ho he hq hγ hin hz hd smooth inv basezero
  refine ⟨k,neg,?_⟩
  intro x hx hcrit
  obtain ⟨t,rfl⟩ := (crit _ hx).mp hcrit
  apply sub_eq_zero.mp
  rw [← df _ (hin (mem_range_self t))]
  ext v
  rw [← eval_grad,prop,dotProduct_zero]
  rfl

/-- The successive magnetic derivatives of field strength as actual scalar
fields in Cartesian space. -/
def strengthDerivative (B : Field) : ℕ → Scalar
  | 0 => strength B
  | n+1 => fun y => fderiv ℝ (strengthDerivative B n) y (B y)

private theorem prolong {B : Field} {γ : ℝ → V} (hγ : AxisParam γ)
    (ht : ∀ t, ∃ a : ℝ, B (γ t) = a • deriv γ t)
    (hb : ∀ t, DifferentiableAt ℝ B (γ t)) {f g : Scalar} {k : ℝ}
    (hf : ∀ t, ContDiffAt ℝ ∞ f (γ t)) (hg : ∀ t, ContDiffAt ℝ ∞ g (γ t))
    (eq : ∀ t, fderiv ℝ f (γ t) = k • fderiv ℝ g (γ t)) (t : ℝ) :
    fderiv ℝ (fun y => fderiv ℝ f y (B y)) (γ t) =
      k • fderiv ℝ (fun y => fderiv ℝ g y (B y)) (γ t) := by
  have df := ((hf t).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have dg := ((hg t).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have vel := (hγ.1.differentiable (by simp) t).hasDerivAt
  have iden : fderiv ℝ f ∘ γ = fun s => k • fderiv ℝ g (γ s) := funext eq
  have a := df.hasFDerivAt.comp_hasDerivAt t vel
  have b := (dg.hasFDerivAt.comp_hasDerivAt t vel).const_smul k
  rw [iden] at a
  have leg := a.unique b
  have two : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have symf := ((hf t).of_le two).isSymmSndFDerivAt (by simp)
  have symg := ((hg t).of_le two).isSymmSndFDerivAt (by simp)
  rw [fderiv_clm_apply df (hb t), fderiv_clm_apply dg (hb t)]
  ext v
  change fderiv ℝ f (γ t) (fderiv ℝ B (γ t) v) + fderiv ℝ (fderiv ℝ f) (γ t) v (B (γ t)) =
    k * (fderiv ℝ g (γ t) (fderiv ℝ B (γ t) v) + fderiv ℝ (fderiv ℝ g) (γ t) v (B (γ t)))
  rw [eq, symf v (B (γ t)), symg v (B (γ t))]
  obtain ⟨r,hr⟩ := ht t
  rw [hr, map_smul, map_smul, leg]
  simp [mul_add]
  ring

/-- At every order the transverse strength measurements obey the same
two-step oscillator recurrence everywhere on the physical magnetic axis. -/
theorem axis_strength_recurrence {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ k : ℝ, k < 0 ∧ ∀ n : ℕ, ∀ x ∈ closure Ω, grad ψ x = 0 →
      fderiv ℝ (strengthDerivative B (n+2)) x = k • fderiv ℝ (strengthDerivative B n) x := by
  obtain ⟨k,neg,hbase⟩ := axis_uniform_frequency ho he hq
  obtain ⟨γ,hγ,hin,crit,hd⟩ := hq.flux.axis
  have hz (s : ℝ) : grad ψ (γ s) = 0 :=
    (crit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  have hb (s : ℝ) := smoothAt_of_near he.smoothB (subset_closure (hin (mem_range_self s)))
  have reg (n : ℕ) (s : ℝ) : ContDiffAt ℝ ∞ (strengthDerivative B n) (γ s) := by
    induction n with
    | zero => exact (data_smooth (hb s)).1
    | succ n ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (hb s)
  have all (n : ℕ) : ∀ s, fderiv ℝ (strengthDerivative B (n+2)) (γ s) =
      k • fderiv ℝ (strengthDerivative B n) (γ s) := by
    induction n with
    | zero => exact fun s => hbase _ (subset_closure (hin (mem_range_self s))) (hz s)
    | succ n ih =>
      exact prolong hγ (flux_axis_tangency ho he hq.flux hγ hin hz hd)
        (fun s => (hb s).differentiableAt (by simp)) (reg _) (reg _) ih
  refine ⟨k,neg,?_⟩
  intro n x hx hcrit
  obtain ⟨t,rfl⟩ := (crit _ hx).mp hcrit
  exact all n t

#print axioms axis_uniform_frequency
#print axioms axis_strength_recurrence
#print axioms axis_strength_linearization
#print axioms axis_restoring_sign
#print axioms generator_numerator
#print axioms flux_covector
#print axioms axis_observations
#print axioms axis_flux_hessian
end QSR.GermFlux
