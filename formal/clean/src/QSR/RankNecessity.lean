import QSR.VacuumRank
import QSR.Current
import QSR.RotationCurrent

noncomputable section
namespace QSR.VacuumRank

open QSR.LocalJet QSR.Target QSR.FluxTransport Matrix Filter Set
open scoped Topology ContDiff

def secondAlong (B : Field) (x : V) : ℝ := fderiv ℝ (alongB B) x (B x)

private theorem grad_smooth {f : Scalar} {x : V} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (grad f) x :=
  coordGradient.contDiff.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))

theorem data_smooth {B : Field} {x : V} (hb : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (strength B) x ∧ ContDiffAt ℝ ∞ (alongB B) x ∧
    ContDiffAt ℝ ∞ (secondAlong B) x ∧ ContDiffAt ℝ ∞ (numerator B) x ∧
    ContDiffAt ℝ ∞ (delta B) x := by
  have hh : ContDiffAt ℝ ∞ (strength B) x := ContDiffAt.sum (s := Finset.univ)
    fun i _ => (contDiffAt_pi.mp hb i).mul (contDiffAt_pi.mp hb i)
  have hg : ContDiffAt ℝ ∞ (alongB B) x := (hh.fderiv_right (m := ∞) (by simp)).clm_apply hb
  have hk : ContDiffAt ℝ ∞ (secondAlong B) x := (hg.fderiv_right (m := ∞) (by simp)).clm_apply hb
  have hn : ContDiffAt ℝ ∞ (numerator B) x :=
    (crossCLM.contDiff.contDiffAt.comp x (grad_smooth hh)).clm_apply (grad_smooth hg)
  exact ⟨hh, hg, hk, hn, (dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hn⟩

private theorem covector_det (A : Jet) (p q r : V) :
    (A *ᵥ p) ⬝ᵥ (q ×₃ r) + p ⬝ᵥ ((A *ᵥ q) ×₃ r) + p ⬝ᵥ (q ×₃ (A *ᵥ r)) =
      A.trace * (p ⬝ᵥ (q ×₃ r)) := by
  simp [Matrix.mulVec, Matrix.trace, Matrix.diag, dotProduct, cross_apply, Fin.sum_univ_three]
  ring

private theorem smooth_two : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

/-- The generator preserves h, g=B(h), k=B(g), and the triple product Δ
for every original strong QS input. -/
theorem generator_invariants {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    fderiv ℝ (strength B) x (u x) = 0 ∧ fderiv ℝ (alongB B) x (u x) = 0 ∧
    fderiv ℝ (secondAlong B) x (u x) = 0 ∧ fderiv ℝ (delta B) x (u x) = 0 := by
  have hB (y : V) (hy : y ∈ Ω) := smoothAt_of_near hE.smoothB (subset_closure hy)
  have hu (y : V) (hy : y ∈ Ω) := (smoothAt_of_near hQ.smoothU (subset_closure hy)).differentiableAt (by simp)
  have hcomm (y : V) (hy : y ∈ Ω) := (interior_identities hΩ hE hQ hy).2.1
  have h0 (y : V) (hy : y ∈ Ω) : fderiv ℝ (strength B) y (u y) = 0 :=
    (interior_identities hΩ hE hQ hy).2.2.1
  have near_h (y : V) (hy : y ∈ Ω) : (fun z => fderiv ℝ (strength B) z (u z)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds hy] with z hz using h0 z hz
  have g0 (y : V) (hy : y ∈ Ω) : fderiv ℝ (alongB B) y (u y) = 0 := by
    have h := commutator_scalar ((hB y hy).differentiableAt (by simp)) (hu y hy)
      ((data_smooth (hB y hy)).1.of_le smooth_two) (near_h y hy)
    simpa only [hcomm y hy, map_zero] using h.symm
  have near_g : (fun z => fderiv ℝ (alongB B) z (u z)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with z hz using g0 z hz
  obtain ⟨hh, hg, _, hn, _⟩ := data_smooth (hB x hx)
  have hb := (hB x hx).differentiableAt (by simp)
  have hU := hu x hx
  have hk := commutator_scalar hb hU (hg.of_le smooth_two) near_g
  refine ⟨h0 x hx, g0 x hx, by simpa only [hcomm x hx, map_zero] using hk.symm, ?_⟩
  have hQ3 : PreservesAt B u x := by
    refine ⟨hb, hU, sub_eq_zero.mp (hcomm x hx), ?_⟩
    have he : (fun z => B z ⬝ᵥ u z) = fun z => u z ⬝ᵥ B z := funext fun z => dotProduct_comm _ _
    rw [he]
    exact hQ.covectorEq x hx
  have hcov := (preservation_values hQ3).1
  obtain ⟨hp, hp'⟩ := grad_transport (hh.of_le smooth_two) hU (near_h x hx)
  obtain ⟨hq, hq'⟩ := grad_transport (hg.of_le smooth_two) hU near_g
  change fderiv ℝ (fun z => dotCLM (B z) (numerator B z)) x (u x) = 0
  rw [dotCLM.fderiv_of_bilinear hb (hn.differentiableAt (by simp))]
  change B x ⬝ᵥ fderiv ℝ (fun z => crossCLM (grad (strength B) z) (grad (alongB B) z)) x (u x)
    + fderiv ℝ B x (u x) ⬝ᵥ numerator B x = 0
  rw [crossCLM.fderiv_of_bilinear hp hq]
  change B x ⬝ᵥ (grad (strength B) x ×₃ fderiv ℝ (grad (alongB B)) x (u x) +
    fderiv ℝ (grad (strength B)) x (u x) ×₃ grad (alongB B) x) +
    fderiv ℝ B x (u x) ⬝ᵥ (grad (strength B) x ×₃ grad (alongB B) x) = 0
  rw [hp', hq', hcov]
  simp only [map_neg, LinearMap.neg_apply, dotProduct_add, dotProduct_neg, neg_dotProduct]
  have h := covector_det (fieldJet u x) (B x) (grad (strength B) x) (grad (alongB B) x)
  rw [hQ.divZero x hx, zero_mul] at h
  linarith

private theorem transfer_at_nonzero {b p q r : V} (hb : b ≠ 0)
    (hp : p ⬝ᵥ b = 0) (hq : q ⬝ᵥ b = 0) (hr : r ⬝ᵥ b = 0) : r ⬝ᵥ (p ×₃ q) = 0 := by
  rw [triple_product_eq_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨b, hb, ?_⟩
  funext i
  fin_cases i <;> simp [Matrix.mulVec, hp, hq, hr]

private theorem often_nonzero {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    ∃ᶠ y in 𝓝 x, u y ≠ 0 := by
  by_contra! hu
  have hvan : ∀ᶠ y in 𝓝 x, u y = 0 := by simpa only [not_ne_iff] using not_frequently.mp hu
  have hgrad : grad ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hΩ.isOpen.mem_nhds hx, hvan] with y hy hzero
    rw [← hQ.crossEq y hy, hzero, map_zero]
  obtain ⟨γ, hγ, hin, hcrit, hnormal⟩ := hQ.flux.axis
  obtain ⟨t, ht⟩ := (hcrit x (subset_closure hx)).mp hgrad.self_of_nhds
  have hψ := (smoothAt_of_near hQ.flux.smoothFlux (subset_closure hx)).of_le smooth_two
  have hzero (s : ℝ) : grad ψ (γ s) = 0 :=
    (hcrit _ (subset_closure (hin (mem_range_self s)))).mpr (mem_range_self s)
  subst x
  have htrace := QSR.AxisHessian.normal_hessian_trace_ne (hγ.2.1 t)
    (QSR.Rotation.critical_tangent_kernel hγ hψ hzero) (hnormal t)
  apply htrace
  simp [fieldJet, Matrix.trace, Matrix.diag, hgrad.fderiv_eq]

private theorem transfer_invariant {Ω : Set V} {B u : Field} {p ψ f : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω)
    (hs : ContDiffAt ℝ ∞ f x) (hfu : ∀ y ∈ Ω, fderiv ℝ f y (u y) = 0) :
    fderiv ℝ f x (numerator B x) = 0 := by
  have hn := (data_smooth (smoothAt_of_near hE.smoothB (subset_closure hx))).2.2.2.1
  have hf := (often_nonzero hΩ hQ hx).and_eventually (hΩ.isOpen.mem_nhds hx)
  have hc := ((hs.fderiv_right (m := ∞) (by simp)).clm_apply hn).continuousAt
  apply (isClosed_singleton (X := ℝ) (x := 0)).mem_of_frequently_of_tendsto _ hc
  apply hf.mono
  rintro y ⟨hyu, hy⟩
  obtain ⟨hh, hg, _, _⟩ := generator_invariants hΩ hE hQ hy
  rw [Set.mem_singleton_iff, ← eval_grad, dotProduct_comm]
  apply transfer_at_nonzero hyu
  · rw [dotProduct_comm, eval_grad, hh]
  · rw [dotProduct_comm, eval_grad, hg]
  · rw [dotProduct_comm, eval_grad, hfu y hy]

private theorem rank_necessity_interior {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ Ω) :
    fderiv ℝ (secondAlong B) x (numerator B x) = 0 ∧ fderiv ℝ (delta B) x (numerator B x) = 0 := by
  obtain ⟨_, _, hk, _, hd⟩ := data_smooth (smoothAt_of_near hE.smoothB (subset_closure hx))
  exact ⟨transfer_invariant hΩ hE hQ hx hk (fun _ hy => (generator_invariants hΩ hE hQ hy).2.2.1),
    transfer_invariant hΩ hE hQ hx hd (fun _ hy => (generator_invariants hΩ hE hQ hy).2.2.2)⟩

/-- The two intrinsic scalar identities extend to the boundary, since all
fields in the target are smooth on neighbourhoods of the closure. -/
theorem strongQS_rank_necessity {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ closure Ω) :
    fderiv ℝ (secondAlong B) x (numerator B x) = 0 ∧ fderiv ℝ (delta B) x (numerator B x) = 0 := by
  obtain ⟨_, _, hk, hn, hd⟩ := data_smooth (smoothAt_of_near hE.smoothB hx)
  have extn (f : Scalar) (hs : ContDiffAt ℝ ∞ f x)
      (hzero : ∀ y ∈ Ω, fderiv ℝ f y (numerator B y) = 0) : fderiv ℝ f x (numerator B x) = 0 := by
    apply (isClosed_singleton (X := ℝ) (x := 0)).mem_of_frequently_of_tendsto _
      ((hs.fderiv_right (m := ∞) (by simp)).clm_apply hn).continuousAt
    exact (mem_closure_iff_frequently.mp hx).mono fun y hy => hzero y hy
  exact ⟨extn _ hk (fun _ hy => (rank_necessity_interior hΩ hE hQ hy).1),
    extn _ hd (fun _ hy => (rank_necessity_interior hΩ hE hQ hy).2)⟩

/-- The third scalar obstruction in the magnetic-field-only tube criterion,
derived on the physical closure from the actual strong-QS input. -/
theorem strongQS_current_rank_necessity {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (hQ : StrongQS Ω B p ψ u) (hx : x ∈ closure Ω) :
    fderiv ℝ (fun y => fderiv ℝ (strength B) y (QSR.Current.current B y)) x (numerator B x) = 0 := by
  let f := fun y => fderiv ℝ (strength B) y (QSR.Current.current B y)
  have smooth (y : V) (hy : y ∈ closure Ω) : ContDiffAt ℝ ∞ f y := by
    have hb := smoothAt_of_near hE.smoothB hy
    exact ((data_smooth hb).1.fderiv_right (m := ∞) (by simp)).clm_apply
      (QSR.Current.current_smoothAt hb)
  have invariant (y : V) (hy : y ∈ Ω) : fderiv ℝ f y (u y) = 0 := by
    have hcl := subset_closure hy
    have hb := smoothAt_of_near hE.smoothB hcl
    have hu := smoothAt_of_near hQ.smoothU hcl
    have near : (fun z => fderiv ℝ (strength B) z (u z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hΩ.isOpen.mem_nhds hy] with z hz using (generator_invariants hΩ hE hQ hz).1
    have row := commutator_scalar
      ((QSR.Current.current_smoothAt hb).differentiableAt (by simp))
      (hu.differentiableAt (by simp)) ((data_smooth hb).1.of_le smooth_two) near
    rw [(QSR.Current.interior_current_commutators hΩ hE hQ hy).1, sub_self, map_zero] at row
    exact row.symm
  apply (isClosed_singleton (X := ℝ) (x := 0)).mem_of_frequently_of_tendsto _
    (((smooth x hx).fderiv_right (m := ∞) (by simp)).clm_apply
      (data_smooth (smoothAt_of_near hE.smoothB hx)).2.2.2.1).continuousAt
  exact (mem_closure_iff_frequently.mp hx).mono fun y hy =>
    transfer_invariant hΩ hE hQ hy (smooth y (subset_closure hy)) invariant

#print axioms strongQS_current_rank_necessity
#print axioms generator_invariants
#print axioms strongQS_rank_necessity

end QSR.VacuumRank
