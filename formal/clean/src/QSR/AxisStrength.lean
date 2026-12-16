import QSR.AxisCurrent
import QSR.AxisPressure
import QSR.VacuumRank

/-! Strength and generator on the Morse–Bott axis of an actual strong-QS input. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.FluxTransport Matrix Set Filter
open scoped Topology ContDiff

private theorem two_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

private theorem parallel_of_cross {b v : V} (hn : b ≠ 0) (hc : b ×₃ v = 0) :
    v = ((b ⬝ᵥ v)/(b ⬝ᵥ b)) • b := by
  have hi : (b ⬝ᵥ b) • v - (b ⬝ᵥ v) • b = (b ×₃ v) ×₃ b := by
    funext i
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hc, LinearMap.map_zero₂, sub_eq_zero] at hi
  have hn' := dotProduct_self_eq_zero.not.mpr hn
  have e := congrArg (fun z : V => (b ⬝ᵥ b)⁻¹ • z) hi
  simpa [smul_smul, hn', div_eq_inv_mul] using e

private theorem tangent_factor {b t : V} (hb : b ≠ 0) (hp : ∃ k : ℝ, b = k • t) :
    ∃ k : ℝ, t = k • b := by
  obtain ⟨k, hk⟩ := hp
  have kn : k ≠ 0 := by intro h; exact hb (by simp [hk, h])
  exact ⟨k⁻¹, by rw [hk, smul_smul, inv_mul_cancel₀ kn, one_smul]⟩

/-- The axial proportionality factor is one constant for the original generator
and the original parametrization, including the possibility of an axial zero. -/
theorem axis_generator_ratio {Ω : Set V} {B u : Field} {p ψ : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hz : ∀ t, grad ψ (γ t) = 0)
    (hdef : ∀ t, NormalDefinite ψ (γ t) (deriv γ t)) :
    ∃ c : ℝ, ∀ t, u (γ t) = c • B (γ t) := by
  let c : ℝ → ℝ := fun t => (B (γ t) ⬝ᵥ u (γ t))/(B (γ t) ⬝ᵥ B (γ t))
  have inside (t : ℝ) := hin (mem_range_self t)
  have hn (t : ℝ) := hE.nonzero _ (subset_closure (inside t))
  have ratio (t : ℝ) : u (γ t) = c t • B (γ t) :=
    parallel_of_cross (hn t) ((hQ.crossEq _ (inside t)).trans (hz t))
  have constant (t : ℝ) : HasDerivAt c 0 t := by
    have hb := (smoothAt_of_near hE.smoothB (subset_closure (inside t))).differentiableAt (by simp)
    have hu := (smoothAt_of_near hQ.smoothU (subset_closure (inside t))).differentiableAt (by simp)
    have ht := (hγ.1.differentiable (by simp) t).hasDerivAt
    have b' := hb.hasFDerivAt.comp_hasDerivAt t ht
    have u' := hu.hasFDerivAt.comp_hasDerivAt t ht
    have hc : DifferentiableAt ℝ c t :=
      (((dotCLM.differentiableAt.comp t b'.differentiableAt).clm_apply u'.differentiableAt).div
        ((dotCLM.differentiableAt.comp t b'.differentiableAt).clm_apply b'.differentiableAt)
        (dotProduct_self_eq_zero.not.mpr (hn t)))
    have eqn : (u ∘ γ) = fun r => c r • (B ∘ γ) r := funext ratio
    have same := u'.unique (eqn ▸ hc.hasDerivAt.smul b')
    obtain ⟨k, hk⟩ := tangent_factor (hn t)
      (flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef t)
    have comm := sub_eq_zero.mp (interior_identities hΩ hE hQ (inside t)).2.1
    rw [ratio t, map_smul] at comm
    change fderiv ℝ u (γ t) (deriv γ t) = c t • fderiv ℝ B (γ t) (deriv γ t) +
      deriv c t • B (γ t) at same
    rw [hk, map_smul, map_smul, ← comm, smul_comm k (c t)] at same
    have zero := (smul_eq_zero.mp (add_eq_left.mp same.symm)).resolve_right (hn t)
    simpa [zero] using hc.hasDerivAt
  have same := is_const_of_deriv_eq_zero (fun t => (constant t).differentiableAt)
    (fun t => (constant t).deriv)
  exact ⟨c 0, fun t => (same t 0) ▸ ratio t⟩

private theorem strength_smooth {B : Field} {x : V} (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (strength B) x :=
  (dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hb

theorem axis_acceleration {Ω : Set V} {B : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hF : Flux Ω B p ψ)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    fderiv ℝ B x (B x) = (1/2 : ℝ) • grad (strength B) x := by
  have hb := (smoothAt_of_near hE.smoothB (subset_closure hx)).differentiableAt (by simp)
  rw [← eval_fieldJet, QSR.Rotation.euler_jet, hE.force _ hx,
    axis_pressure_gradient_zero hΩ hE.smoothP hF (subset_closure hx) hz, zero_add,
    ← grad_dot hb hb]
  rfl

/-- A zero of the generator forces the strength gradient to be parallel to B.
The definite quadratic form is tested on B × grad(|B|²) in the ambient frame. -/
private theorem zero_generator_parallel {Ω : Set V} {B u : Field} {p ψ : Scalar} {x t : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hu0 : u x = 0) (ht : ∃ z : ℝ, t = z • B x)
    (hdef : NormalDefinite ψ x t) : B x ×₃ grad (strength B) x = 0 := by
  have hbs := smoothAt_of_near hE.smoothB (subset_closure hx)
  have hb := hbs.differentiableAt (by simp)
  have hu := (smoothAt_of_near hQ.smoothU (subset_closure hx)).differentiableAt (by simp)
  let v := B x ×₃ grad (strength B) x
  let dv := fderiv ℝ u x v
  have hH : fderiv ℝ (grad ψ) x v = B x ×₃ dv := by
    have eqn : (fun y => B y ×₃ u y) =ᶠ[𝓝 x] grad ψ := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using hQ.crossEq y hy
    rw [← eqn.fderiv_eq]
    change fderiv ℝ (fun y => crossCLM (B y) (u y)) x v = _
    rw [crossCLM.fderiv_of_bilinear hb hu]
    change B x ×₃ dv + (fderiv ℝ B x v) ×₃ u x = _
    simp [hu0]
  have hBorth : dv ⬝ᵥ B x = 0 := by
    have hgrad := hQ.covectorEq x hx
    simp [hu0] at hgrad
    have he : fderiv ℝ (fun z => u z ⬝ᵥ B z) x v = 0 := by
      rw [← eval_grad, hgrad, dotProduct_zero]
    change fderiv ℝ (fun y => dotCLM (u y) (B y)) x v = 0 at he
    rw [dotCLM.fderiv_of_bilinear hu hb] at he
    change u x ⬝ᵥ fderiv ℝ B x v + dv ⬝ᵥ B x = 0 at he
    simpa [hu0] using he
  have horth : dv ⬝ᵥ grad (strength B) x = 0 := by
    have hn : (fun y => fderiv ℝ (strength B) y (u y)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy using (interior_identities hΩ hE hQ hy).2.2.1
    have hd := ((strength_smooth hbs).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have he := hn.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply hd hu, fderiv_const] at he
    have q := DFunLike.congr_fun he v
    change fderiv ℝ (strength B) x dv + fderiv ℝ (fderiv ℝ (strength B)) x v (u x) = 0 at q
    simpa only [eval_grad, hu0, map_zero, add_zero] using q
  have hzero : fderiv ℝ (grad ψ) x v ⬝ᵥ v = 0 := by
    rw [hH]
    change (B x ×₃ dv) ⬝ᵥ (B x ×₃ grad (strength B) x) = 0
    rw [cross_dot_cross, horth, hBorth, mul_zero, mul_zero, sub_zero]
  have htorth : t ⬝ᵥ v = 0 := by
    obtain ⟨z, rfl⟩ := ht
    simp [v, smul_dotProduct, dot_self_cross]
  change v = 0
  by_contra hn
  rcases hdef with pos | neg
  · exact (pos v hn htorth).ne' hzero
  · exact (neg v hn htorth).ne hzero

private theorem closed_direction_changes {b : ℝ → V} {γ : ℝ → V} (hγ : AxisParam γ)
    (hn : ∀ t, b t ≠ 0) (ht : ∀ t, ∃ z : ℝ, b t = z • deriv γ t) :
    ¬ (∀ t, ∃ m : ℝ, HasDerivAt b (m • b t) t) := by
  intro h
  let a := b 0
  let f : ℝ → ℝ := fun t => (a ⬝ᵥ b t)^2/(b t ⬝ᵥ b t)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    obtain ⟨m, hm⟩ := h t
    have h1 := (dotCLM a).hasFDerivAt.comp_hasDerivAt t hm
    have h2 := (dotCLM.hasFDerivAt_of_bilinear hm.hasFDerivAt hm.hasFDerivAt).hasDerivAt
    have h2' : HasDerivAt (fun s => b s ⬝ᵥ b s) (2*m*(b t ⬝ᵥ b t)) t := by
      convert h2 using 1
      change 2*m*(b t ⬝ᵥ b t) = b t ⬝ᵥ (1 : ℝ) • m • b t + ((1 : ℝ) • m • b t) ⬝ᵥ b t
      simp [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hratio := (h1.pow 2).div h2' (dotProduct_self_eq_zero.not.mpr (hn t))
    convert hratio using 1
    change 0 = (2*(a ⬝ᵥ b t)^(2-1)*(a ⬝ᵥ m • b t)*(b t ⬝ᵥ b t)-
        (a ⬝ᵥ b t)^2*(2*m*(b t ⬝ᵥ b t)))/(b t ⬝ᵥ b t)^2
    simp [dotProduct_smul, smul_eq_mul]
    ring
  obtain ⟨s, hs⟩ := QSR.Rotation.axis_height_rolle hγ a
  obtain ⟨z, hz⟩ := ht s
  have hz' : a ⬝ᵥ b s = 0 := by rw [hz, dotProduct_smul, hs, smul_zero]
  have same := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) 0 s
  change (b 0 ⬝ᵥ b 0)^2/(b 0 ⬝ᵥ b 0) = (a ⬝ᵥ b s)^2/(b s ⬝ᵥ b s) at same
  rw [hz', zero_pow (by decide), zero_div] at same
  exact (div_ne_zero (pow_ne_zero _ (dotProduct_self_eq_zero.not.mpr (hn 0)))
    (dotProduct_self_eq_zero.not.mpr (hn 0))) same

/-- A regular closed axis excludes the zero factor. Strength is constant on
this same axis for the given generator; the pressure profile is arbitrary. -/
theorem axis_generator_and_strength {Ω : Set V} {B u : Field} {p ψ : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hz : ∀ t, grad ψ (γ t) = 0)
    (hdef : ∀ t, NormalDefinite ψ (γ t) (deriv γ t)) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ t, u (γ t) = c • B (γ t)) ∧
      ∀ s t, strength B (γ s) = strength B (γ t) := by
  obtain ⟨c, hc⟩ := axis_generator_ratio hΩ hE hQ hγ hin hz hdef
  have hmem (t : ℝ) := hin (mem_range_self t)
  have hne (t : ℝ) := hE.nonzero _ (subset_closure (hmem t))
  have hb (t : ℝ) := smoothAt_of_near hE.smoothB (subset_closure (hmem t))
  have ht := flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef
  have hn : c ≠ 0 := by
    intro hn
    have hu0 (t : ℝ) : u (γ t) = 0 := by simp [hc, hn]
    apply closed_direction_changes (b := B ∘ γ) hγ hne ht
    intro t
    obtain ⟨r, hr⟩ := tangent_factor (hne t) (ht t)
    have cross := zero_generator_parallel hΩ hE hQ (hmem t) (hu0 t) ⟨r, hr⟩ (hdef t)
    have parallel := parallel_of_cross (hne t) cross
    have eqn := axis_acceleration hΩ hE hQ.flux (hmem t) (hz t)
    have db := (hb t).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt t
      (hγ.1.differentiable (by simp) t).hasDerivAt
    rw [hr, map_smul, eqn, parallel, smul_smul, smul_smul] at db
    exact ⟨_, db⟩
  refine ⟨c, hn, hc, ?_⟩
  have dh (t : ℝ) : HasDerivAt (strength B ∘ γ) 0 t := by
    obtain ⟨r, hr⟩ := tangent_factor (hne t) (ht t)
    have inv := (interior_identities hΩ hE hQ (hmem t)).2.2.1
    change fderiv ℝ (strength B) (γ t) (u (γ t)) = 0 at inv
    rw [hc t, map_smul, smul_eq_mul] at inv
    have db := (strength_smooth (hb t)).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt t
      (hγ.1.differentiable (by simp) t).hasDerivAt
    simpa [hr, (mul_eq_zero.mp inv).resolve_left hn] using db
  exact is_const_of_deriv_eq_zero (fun t => (dh t).differentiableAt) (fun t => (dh t).deriv)

private def covectorAction : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.pi fun i => dotCLM (A (basisVec i))
      map_add' := by
        intro A B
        ext v i
        change (A (basisVec i) + B (basisVec i)) ⬝ᵥ v = _
        exact add_dotProduct _ _ _
      map_smul' := by
        intro c A
        ext v i
        change (c • A (basisVec i)) ⬝ᵥ v = _
        exact smul_dotProduct _ _ _ }

/-- A critical point of any invariant scalar propagates around the
entire physical axis by covector transport under the original generator. -/
theorem axis_invariant_critical {Ω : Set V} {B u : Field} {p ψ f : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hz : ∀ t, grad ψ (γ t) = 0)
    (hdef : ∀ t, NormalDefinite ψ (γ t) (deriv γ t))
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y) (hi : ∀ y ∈ Ω, fderiv ℝ f y (u y) = 0)
    {s : ℝ} (zero : grad f (γ s) = 0) : ∀ t, grad f (γ t) = 0 := by
  obtain ⟨c,hc,hpar,_⟩ := axis_generator_and_strength hΩ hE hQ hγ hin hz hdef
  have hx (t : ℝ) := hin (mem_range_self t)
  have hn (t : ℝ) := hE.nonzero _ (subset_closure (hx t))
  have hu (t : ℝ) := smoothAt_of_near hQ.smoothU (subset_closure (hx t))
  have ht := flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef
  let q : ℝ → ℝ := fun t => (u (γ t) ⬝ᵥ deriv γ t)/(u (γ t) ⬝ᵥ u (γ t))
  have hun (t : ℝ) : u (γ t) ≠ 0 := hpar t ▸ smul_ne_zero hc (hn t)
  have velocity (t : ℝ) : deriv γ t = q t • u (γ t) := by
    apply parallel_of_cross (hun t)
    obtain ⟨r, hr⟩ := ht t
    simp only [hpar, hr, LinearMap.map_smul₂, cross_self, smul_zero]
  have uc : Continuous (u ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
    (hu t).continuousAt.comp hγ.1.continuous.continuousAt
  have qc : Continuous q :=
    (((dotCLM.continuous.comp uc).clm_apply (hγ.1.continuous_deriv (by simp))).div
      ((dotCLM.continuous.comp uc).clm_apply uc) (fun t => dotProduct_self_eq_zero.not.mpr (hun t)))
  have dc : Continuous (fderiv ℝ u ∘ γ) := continuous_iff_continuousAt.mpr fun t =>
    ((hu t).fderiv_right (m := ∞) (by simp)).continuousAt.comp hγ.1.continuous.continuousAt
  let A := fun t => (-q t) • covectorAction (fderiv ℝ u (γ t))
  let g := grad f ∘ γ
  intro t
  apply QSR.LinearPropagation.zero_of_linear_ode A g (qc.neg.smul (covectorAction.continuous.comp dc)) _ zero
  intro v
  have inv : (fun y => fderiv ℝ f y (u y)) =ᶠ[𝓝 (γ v)] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds (hx v)] with y hy using hi y hy
  obtain ⟨hg, he⟩ := grad_transport (hf _ (hx v)) ((hu v).differentiableAt (by simp)) inv
  have dg := hg.hasFDerivAt.comp_hasDerivAt v (hγ.1.differentiable (by simp) v).hasDerivAt
  rw [velocity, map_smul, he, smul_neg, ← neg_smul] at dg
  exact dg

/-- Original hypotheses imply a nonzero normal magnetic acceleration at
*each* axis point, in the given Cartesian metric and without reparametrizing. -/
theorem axis_acceleration_normal_nonzero {Ω : Set V} {B u : Field} {p ψ : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hz : ∀ t, grad ψ (γ t) = 0)
    (hdef : ∀ t, NormalDefinite ψ (γ t) (deriv γ t)) (s : ℝ) :
    B (γ s) ⬝ᵥ fderiv ℝ B (γ s) (B (γ s)) = 0 ∧ fderiv ℝ B (γ s) (B (γ s)) ≠ 0 := by
  obtain ⟨c, hc, hpar, _⟩ := axis_generator_and_strength hΩ hE hQ hγ hin hz hdef
  have hx (t : ℝ) := hin (mem_range_self t)
  have hn (t : ℝ) := hE.nonzero _ (subset_closure (hx t))
  have hb (t : ℝ) := smoothAt_of_near hE.smoothB (subset_closure (hx t))
  have hu (t : ℝ) := smoothAt_of_near hQ.smoothU (subset_closure (hx t))
  have ht := flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef
  have acc (t : ℝ) := axis_acceleration hΩ hE hQ.flux (hx t) (hz t)
  constructor
  · have inv := (interior_identities hΩ hE hQ (hx s)).2.2.1
    rw [hpar s, map_smul, smul_eq_mul, eval_strength ((hb s).differentiableAt (by simp)), eval_fieldJet] at inv
    exact (mul_eq_zero.mp ((mul_eq_zero.mp inv).resolve_left hc)).resolve_left (by norm_num)
  intro hzero
  have zero := (smul_eq_zero.mp ((acc s).symm.trans hzero)).resolve_left (by norm_num)
  have propagated := axis_invariant_critical hΩ hE hQ hγ hin hz hdef
    (fun _ hy => (strength_smooth (smoothAt_of_near hE.smoothB (subset_closure hy))).of_le two_smooth)
    (fun _ hy => (interior_identities hΩ hE hQ hy).2.2.1) zero
  apply closed_direction_changes (b := B ∘ γ) hγ hn ht
  intro t
  obtain ⟨r, hr⟩ := tangent_factor (hn t) (ht t)
  have db := (hb t).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt t
    (hγ.1.differentiable (by simp) t).hasDerivAt
  have z : grad (strength B) (γ t) = 0 := propagated t
  exact ⟨0, by simpa [hr, acc t, z] using db⟩

/-- Nonvanishing curvature for the actual parameter supplied by `Flux.axis`.
There is no unit-speed or time-of-flight normalization. -/
theorem axis_curvature_nonzero {Ω : Set V} {B u : Field} {p ψ : Scalar} {γ : ℝ → V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hγ : AxisParam γ) (hin : range γ ⊆ Ω) (hz : ∀ t, grad ψ (γ t) = 0)
    (hdef : ∀ t, NormalDefinite ψ (γ t) (deriv γ t)) (t : ℝ) :
    deriv γ t ×₃ deriv (deriv γ) t ≠ 0 := by
  let b := B ∘ γ
  let q : ℝ → ℝ := fun s => (b s ⬝ᵥ deriv γ s)/(b s ⬝ᵥ b s)
  have hn (s : ℝ) : b s ≠ 0 := hE.nonzero _ (subset_closure (hin (mem_range_self s)))
  have velocity (s : ℝ) : deriv γ s = q s • b s := by
    apply parallel_of_cross (hn s)
    obtain ⟨r, hr⟩ := flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef s
    change B (γ s) ×₃ deriv γ s = 0
    simp only [hr, LinearMap.map_smul₂, cross_self, smul_zero]
  have qn : q t ≠ 0 := by intro H; exact hγ.2.1 t (by simp [velocity t, H])
  have hb := (smoothAt_of_near hE.smoothB (subset_closure (hin (mem_range_self t)))).differentiableAt (by simp)
  have bt := hb.hasFDerivAt.comp_hasDerivAt t (hγ.1.differentiable (by simp) t).hasDerivAt
  have qd : DifferentiableAt ℝ q t :=
    (((dotCLM.differentiableAt.comp t bt.differentiableAt).clm_apply
      ((contDiff_infty_iff_deriv.mp hγ.1).2.differentiable (by simp) t)).div
      ((dotCLM.differentiableAt.comp t bt.differentiableAt).clm_apply bt.differentiableAt)
      (dotProduct_self_eq_zero.not.mpr (hn t)))
  let w := fderiv ℝ B (γ t) (b t)
  have gamma2 : deriv (deriv γ) t = q t • (q t • w) + deriv q t • b t := by
    have eqn : deriv γ = fun s => q s • b s := funext velocity
    rw [velocity t, map_smul] at bt
    rw [eqn]
    exact (qd.hasDerivAt.smul bt).deriv
  obtain ⟨hw, hwne⟩ := axis_acceleration_normal_nonzero hΩ hE hQ hγ hin hz hdef t
  change b t ⬝ᵥ w = 0 at hw
  change w ≠ 0 at hwne
  intro zero
  obtain hh := parallel_of_cross (hγ.2.1 t) zero
  generalize (deriv γ t ⬝ᵥ deriv (deriv γ) t)/(deriv γ t ⬝ᵥ deriv γ t) = r at hh
  rw [gamma2, velocity t] at hh
  have obs := congrArg (fun z : V => z ⬝ᵥ w) hh
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hw, mul_zero, add_zero] at obs
  exact (mul_ne_zero qn (mul_ne_zero qn (dotProduct_self_eq_zero.not.mpr hwne))) obs

/-- Uniform field geometry on the original critical set, with no extra axis
data or assumptions on its parametrization supplied by the caller. -/
theorem strongQS_axis_geometry {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) :
    ∃ c H : ℝ, c ≠ 0 ∧ 0 < H ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      u x = c • B x ∧ B x ⬝ᵥ B x = H ∧
        B x ⬝ᵥ fderiv ℝ B x (B x) = 0 ∧ fderiv ℝ B x (B x) ≠ 0 := by
  obtain ⟨γ, hγ, hin, hc, hd⟩ := hQ.flux.axis
  have hz (t : ℝ) : grad ψ (γ t) = 0 :=
    (hc _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  obtain ⟨c, hn, hp, hs⟩ := axis_generator_and_strength hΩ hE hQ hγ hin hz hd
  refine ⟨c, B (γ 0) ⬝ᵥ B (γ 0), hn, ?_, ?_⟩
  · exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (B (γ 0) i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr (hE.nonzero _ (subset_closure (hin (mem_range_self 0))))))
  · intro x hx hcrit
    obtain ⟨t, rfl⟩ := (hc x hx).mp hcrit
    exact ⟨hp t, hs t 0, axis_acceleration_normal_nonzero hΩ hE hQ hγ hin hz hd t⟩

/-- At every critical point of an original strong-QS flux the two true field
invariants `h = B·B`, `g = D_B h` have independent differentials. The signed
triple product is nonzero even in a current-carrying equilibrium. -/
theorem strongQS_axis_rank {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (hcrit : grad ψ x = 0) : QSR.VacuumRank.delta B x ≠ 0 := by
  obtain ⟨γ, hγ, hin, critical, hdef⟩ := hQ.flux.axis
  obtain ⟨s, hxs⟩ := (critical _ hx).mp hcrit
  have hmem : x ∈ Ω := hxs ▸ hin (mem_range_self s)
  have hz (t : ℝ) : grad ψ (γ t) = 0 :=
    (critical _ (subset_closure (hin (mem_range_self t)))).mpr (mem_range_self t)
  obtain ⟨c, _, hp, _⟩ := axis_generator_and_strength hΩ hE hQ hγ hin hz hdef
  let W : Field := fun y => u y - c • B y
  have w0 : W x = 0 := by simp [W, ← hxs, hp]
  have hbs := smoothAt_of_near hE.smoothB hx
  have hb := hbs.differentiableAt (by simp)
  have hu := (smoothAt_of_near hQ.smoothU hx).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ W x := hu.sub (hb.const_smul c)
  let v := B x ×₃ grad (strength B) x
  let dw := fderiv ℝ W x v
  have hH : fderiv ℝ (grad ψ) x v = B x ×₃ dw := by
    have eqn : (fun y => B y ×₃ W y) =ᶠ[𝓝 x] grad ψ := by
      filter_upwards [hΩ.isOpen.mem_nhds hmem] with y hy
      simp [W, map_sub, map_smul, hQ.crossEq y hy]
    rw [← eqn.fderiv_eq]
    change fderiv ℝ (fun y => crossCLM (B y) (W y)) x v = _
    rw [crossCLM.fderiv_of_bilinear hb hw]
    change B x ×₃ dw + (fderiv ℝ B x v) ×₃ W x = _
    simp [w0]
  have hh := strength_smooth hbs
  have hd := (hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have gdiff : DifferentiableAt ℝ (alongB B) x := hd.clm_apply hb
  have dWh : dw ⬝ᵥ grad (strength B) x = -(c * fderiv ℝ (alongB B) x v) := by
    have near : (fun y => fderiv ℝ (strength B) y (W y)) =ᶠ[𝓝 x] fun y => (-c) * alongB B y := by
      filter_upwards [hΩ.isOpen.mem_nhds hmem] with y hy
      have hi := (interior_identities hΩ hE hQ hy).2.2.1
      change fderiv ℝ (strength B) y (u y) = 0 at hi
      simp [W, alongB, map_sub, map_smul, hi]
    have eqn := near.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply hd hw, fderiv_const_mul gdiff] at eqn
    have h := DFunLike.congr_fun eqn v
    change fderiv ℝ (strength B) x dw + fderiv ℝ (fderiv ℝ (strength B)) x v (W x) =
      -c * fderiv ℝ (alongB B) x v at h
    simpa [eval_grad, w0] using h
  have acc := axis_acceleration hΩ hE hQ.flux hmem hcrit
  obtain ⟨orth, ne⟩ := axis_acceleration_normal_nonzero hΩ hE hQ hγ hin hz hdef s
  rw [hxs, acc, dotProduct_smul, smul_eq_mul] at orth
  have bn : B x ⬝ᵥ grad (strength B) x = 0 := (mul_eq_zero.mp orth).resolve_left (by norm_num)
  have vn : v ≠ 0 := by
    intro zero
    have gp := parallel_of_cross (hE.nonzero _ hx) zero
    rw [bn, zero_div, zero_smul] at gp
    exact ne (by rw [hxs, acc, gp, smul_zero])
  obtain ⟨r, hr⟩ := tangent_factor (hE.nonzero _ (subset_closure (hin (mem_range_self s))))
    (flux_axis_tangency hΩ hE hQ.flux hγ hin hz hdef s)
  have tv : deriv γ s ⬝ᵥ v = 0 := by simp [hr, hxs, v, smul_dotProduct]
  intro obstruction
  have delta_id : fderiv ℝ (alongB B) x v = QSR.VacuumRank.delta B x := by
    rw [← eval_grad, dotProduct_comm]
    exact triple_product_permutation _ _ _
  have qzero : fderiv ℝ (grad ψ) x v ⬝ᵥ v = 0 := by
    rw [hH]
    change (B x ×₃ dw) ⬝ᵥ (B x ×₃ grad (strength B) x) = 0
    simp [cross_dot_cross, dWh, bn, delta_id, obstruction]
  rw [← hxs] at qzero
  rcases hdef s with pos | neg
  · exact (pos v vn tv).ne' qzero
  · exact (neg v vn tv).ne qzero

/-- At any two critical points of the same original strong-QS flux, the
determinants of the intrinsic frames have the same strict sign. -/
theorem strongQS_axis_orientation {Ω : Set V} {B u : Field} {p ψ : Scalar} {x y : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (hxc : grad ψ x = 0)
    (hy : y ∈ closure Ω) (hyc : grad ψ y = 0) :
    0 < QSR.VacuumRank.delta B x * QSR.VacuumRank.delta B y := by
  obtain ⟨γ,hγ,hin,hcrit,_⟩ := hQ.flux.axis
  obtain ⟨s,rfl⟩ := (hcrit _ hx).mp hxc
  obtain ⟨t,rfl⟩ := (hcrit _ hy).mp hyc
  let d : ℝ → ℝ := QSR.VacuumRank.delta B ∘ γ
  have hn (v : ℝ) : d v ≠ 0 := by
    have hm := subset_closure (hin (mem_range_self v))
    exact strongQS_axis_rank hΩ hE hQ hm ((hcrit _ hm).mpr (mem_range_self v))
  have hc : Continuous d := by
    apply continuous_iff_continuousAt.mpr
    intro v
    have hb := smoothAt_of_near hE.smoothB (subset_closure (hin (mem_range_self v)))
    have hh := strength_smooth hb
    have hg : ContDiffAt ℝ ∞ (alongB B) (γ v) :=
      (hh.fderiv_right (m := ∞) (by simp)).clm_apply hb
    have dg (f : Scalar) (hf : ContDiffAt ℝ ∞ f (γ v)) : DifferentiableAt ℝ (grad f) (γ v) :=
      coordGradient.differentiableAt.comp _
        ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    have dnum : DifferentiableAt ℝ (QSR.VacuumRank.numerator B) (γ v) :=
      (crossCLM.hasFDerivAt_of_bilinear (dg _ hh).hasFDerivAt (dg _ hg).hasFDerivAt).differentiableAt
    exact (dotCLM.hasFDerivAt_of_bilinear (hb.differentiableAt (by simp)).hasFDerivAt
      dnum.hasFDerivAt).continuousAt.comp hγ.1.continuous.continuousAt
  change 0 < d s * d t
  rcases lt_or_gt_of_ne (hn s) with hs|hs <;> rcases lt_or_gt_of_ne (hn t) with ht|ht
  · exact mul_pos_of_neg_of_neg hs ht
  · obtain ⟨v,hv⟩ := intermediate_value_univ s t hc ⟨hs.le,ht.le⟩
    exact (hn v hv).elim
  · obtain ⟨v,hv⟩ := intermediate_value_univ t s hc ⟨ht.le,hs.le⟩
    exact (hn v hv).elim
  · exact mul_pos hs ht

def intrinsicAxisFrame (B : Field) (x : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![B x, grad (strength B) x, grad (alongB B) x]

/-- A matrix carrying the three physical frame rows at one axis point to
the rows at another must preserve orientation. -/
theorem strongQS_frame_det_positive {Ω : Set V} {B u : Field} {p ψ : Scalar} {x y : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u)
    (hx : x ∈ closure Ω) (hxc : grad ψ x = 0) (hy : y ∈ closure Ω) (hyc : grad ψ y = 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (transform : intrinsicAxisFrame B y = intrinsicAxisFrame B x * R) :
    0 < R.det := by
  have ho := strongQS_axis_orientation hΩ hE hQ hx hxc hy hyc
  unfold QSR.VacuumRank.delta QSR.VacuumRank.numerator at ho
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![B x, grad (strength B) x, grad (alongB B) x]
  let C : Matrix (Fin 3) (Fin 3) ℝ := ![B y, grad (strength B) y, grad (alongB B) y]
  have hd : C.det = A.det * R.det := (congrArg Matrix.det transform).trans (Matrix.det_mul A R)
  simp only [triple_product_eq_det] at ho
  change 0 < A.det * C.det at ho
  rw [hd, ← mul_assoc, ← pow_two] at ho
  exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (fun hz => by simp [hz] at ho))).mp ho

#print axioms axis_generator_ratio
#print axioms axis_generator_and_strength
#print axioms axis_acceleration_normal_nonzero
#print axioms axis_curvature_nonzero
#print axioms strongQS_axis_geometry
#print axioms strongQS_axis_rank
#print axioms strongQS_axis_orientation
#print axioms strongQS_frame_det_positive

end QSR.Target
