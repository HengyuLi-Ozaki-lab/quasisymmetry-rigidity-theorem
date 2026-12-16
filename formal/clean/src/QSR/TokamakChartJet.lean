import QSR.TokamakContinuation
import QSR.TokamakRotationOutput

/-! Transfer the physical pushforward through a smooth chart whose full Cartesian
jet at the mark is the identity. The reference field only needs to commute with
the rotation in a neighborhood of that mark. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Filter Set Function
open scoped Topology ContDiff

section Jets
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem jets_of_germ {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) :
    ftaylorSeries ℝ f x = ftaylorSeries ℝ g x := by
  funext n
  rw [← ftaylorSeriesWithin_univ, ← ftaylorSeriesWithin_univ]
  apply Filter.EventuallyEq.iteratedFDerivWithin_eq
  · simpa using h
  · exact h.self_of_nhds

private theorem jets_value {f g : E → F} {x : E}
    (h : ftaylorSeries ℝ f x = ftaylorSeries ℝ g x) : f x = g x := by
  have eqn := congrArg (fun p : FormalMultilinearSeries ℝ E F => p 0 (fun _ => 0)) h
  simpa [ftaylorSeries] using eqn

private theorem jets_derivative {f g : E → F} {x : E}
    (h : ftaylorSeries ℝ f x = ftaylorSeries ℝ g x) :
    ftaylorSeries ℝ (fderiv ℝ f) x = ftaylorSeries ℝ (fderiv ℝ g) x := by
  funext n
  have eqn := congrFun h (n+1)
  change iteratedFDeriv ℝ (n+1) f x = iteratedFDeriv ℝ (n+1) g x at eqn
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right] at eqn
  exact (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.injective eqn

private theorem jets_comp {f₁ f₂ : E → F} {g₁ g₂ : F → G} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x)
    (hg₁ : ContDiffAt ℝ ∞ g₁ (f₁ x)) (hg₂ : ContDiffAt ℝ ∞ g₂ (f₂ x))
    (hi : ftaylorSeries ℝ f₁ x = ftaylorSeries ℝ f₂ x)
    (ho : ftaylorSeries ℝ g₁ (f₁ x) = ftaylorSeries ℝ g₂ (f₂ x)) :
    ftaylorSeries ℝ (g₁ ∘ f₁) x = ftaylorSeries ℝ (g₂ ∘ f₂) x := by
  funext n
  change iteratedFDeriv ℝ n _ x = iteratedFDeriv ℝ n _ x
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
  rw [iteratedFDeriv_comp hg₁ hf₁ hn, iteratedFDeriv_comp hg₂ hf₂ hn, hi, ho]

private theorem jets_pair {f₁ f₂ : E → F} {g₁ g₂ : E → G} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x)
    (hg₁ : ContDiffAt ℝ ∞ g₁ x) (hg₂ : ContDiffAt ℝ ∞ g₂ x)
    (hi : ftaylorSeries ℝ f₁ x = ftaylorSeries ℝ f₂ x)
    (hj : ftaylorSeries ℝ g₁ x = ftaylorSeries ℝ g₂ x) :
    ftaylorSeries ℝ (fun y => (f₁ y, g₁ y)) x = ftaylorSeries ℝ (fun y => (f₂ y, g₂ y)) x := by
  funext n
  have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
  apply ContinuousMultilinearMap.ext
  intro v
  apply Prod.ext
  · let L := ContinuousLinearMap.fst ℝ F G
    have h₁ := L.iteratedFDeriv_comp_left (hf₁.prodMk hg₁) (i := n) hn
    have h₂ := L.iteratedFDeriv_comp_left (hf₂.prodMk hg₂) (i := n) hn
    exact congrArg (fun m => m v) (h₁.symm.trans ((congrFun hi n).trans h₂))
  · let L := ContinuousLinearMap.snd ℝ F G
    have h₁ := L.iteratedFDeriv_comp_left (hf₁.prodMk hg₁) (i := n) hn
    have h₂ := L.iteratedFDeriv_comp_left (hf₂.prodMk hg₂) (i := n) hn
    exact congrArg (fun m => m v) (h₁.symm.trans ((congrFun hj n).trans h₂))

private theorem jets_apply {f₁ f₂ : E → F →L[ℝ] G} {g₁ g₂ : E → F} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x)
    (hg₁ : ContDiffAt ℝ ∞ g₁ x) (hg₂ : ContDiffAt ℝ ∞ g₂ x)
    (hi : ftaylorSeries ℝ f₁ x = ftaylorSeries ℝ f₂ x)
    (hj : ftaylorSeries ℝ g₁ x = ftaylorSeries ℝ g₂ x) :
    ftaylorSeries ℝ (fun y => f₁ y (g₁ y)) x = ftaylorSeries ℝ (fun y => f₂ y (g₂ y)) x := by
  have h := jets_pair hf₁ hf₂ hg₁ hg₂ hi hj
  have ev : ContDiff ℝ ∞ (fun p : (F →L[ℝ] G) × F => p.1 p.2) := contDiff_fst.clm_apply contDiff_snd
  exact jets_comp (hf₁.prodMk hg₁) (hf₂.prodMk hg₂) ev.contDiffAt ev.contDiffAt h
    (congrArg (ftaylorSeries ℝ _) (jets_value h))

end Jets

/-- A smooth pushforward by a chart with identity Cartesian jet preserves the
reference field's entire jet. The hypotheses only concern germs at the mark. -/
theorem tokamak_pushforward_field_jet {H B ref : Field} {x : V}
    (hc : ContDiffAt ℝ ∞ H x) (hb : ContDiffAt ℝ ∞ B x) (hr : ContDiffAt ℝ ∞ ref x)
    (chart : ftaylorSeries ℝ H x = ftaylorSeries ℝ id x)
    (push : B ∘ H =ᶠ[𝓝 x] fun y => fderiv ℝ H y (ref y)) :
    ftaylorSeries ℝ B x = ftaylorSeries ℝ ref x := by
  have fixed : H x = x := jets_value chart
  have left := jets_comp hc contDiffAt_id (fixed.symm ▸ hb) hb chart
    (congrArg (ftaylorSeries ℝ B) fixed)
  have hid : ContDiffAt ℝ ∞ (id : V → V) x := contDiffAt_id
  have right := jets_apply (hc.fderiv_right (m := ∞) (by simp))
    (hid.fderiv_right (m := ∞) (by simp)) hr hr (jets_derivative chart) rfl
  simpa [Function.comp_def, fderiv_id] using left.symm.trans ((jets_of_germ push).trans right)

/-- The Cartesian jet of a real rotation commutator vanishes when the field
has the jet of a locally commuting smooth reference field. -/
theorem tokamak_reference_jet_flat_rotation {B ref : Field} {a o x : V}
    (hb : ContDiffAt ℝ ∞ B x) (hr : ContDiffAt ℝ ∞ ref x)
    (fields : ftaylorSeries ℝ B x = ftaylorSeries ℝ ref x)
    (comm : variation (K a o) ref =ᶠ[𝓝 x] 0) :
    ∀ n, iteratedFDeriv ℝ n (variation (K a o) B) x = 0 := by
  have hk : ContDiffAt ℝ ∞ (K a o) x :=
    ((crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hdB := hb.fderiv_right (m := ∞) (by simp)
  have hdr := hr.fderiv_right (m := ∞) (by simp)
  have hdK := hk.fderiv_right (m := ∞) (by simp)
  have left := jets_apply hdB hdr hk hk (jets_derivative fields) rfl
  have right := jets_apply hdK hdK hb hr rfl fields
  have pair := jets_pair (hdB.clm_apply hk) (hdr.clm_apply hk)
    (hdK.clm_apply hb) (hdK.clm_apply hr) left right
  have sub : ContDiff ℝ ∞ (fun p : V × V => p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have both : ftaylorSeries ℝ (variation (K a o) B) x = ftaylorSeries ℝ (variation (K a o) ref) x :=
    jets_comp ((hdB.clm_apply hk).prodMk (hdK.clm_apply hb)) ((hdr.clm_apply hk).prodMk (hdK.clm_apply hr))
      sub.contDiffAt sub.contDiffAt pair (congrArg (ftaylorSeries ℝ _) (jets_value pair))
  intro n
  have hz := congrFun (both.trans (jets_of_germ comm)) n
  change iteratedFDeriv ℝ n _ x = iteratedFDeriv ℝ n (fun _ : V => (0 : V)) x at hz
  simpa only [iteratedFDeriv_zero_fun, Pi.zero_apply] using hz

/-- An interior analytic magnetic field has a full closed-domain output for the
specified rotation if its actual pushforward chart is tangent to the identity to
all orders at one mark and its smooth reference is locally rotation invariant. -/
theorem analytic_tokamak_chart_gives_output {Ω : Set V} {B u H ref : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ana : AnalyticOnNhd ℝ B Ω) {a o x : V} (ha : a ≠ 0) (hx : x ∈ Ω)
    (hc : ContDiffAt ℝ ∞ H x) (hr : ContDiffAt ℝ ∞ ref x)
    (chart : ftaylorSeries ℝ H x = ftaylorSeries ℝ id x)
    (push : B ∘ H =ᶠ[𝓝 x] fun y => fderiv ℝ H y (ref y))
    (comm : variation (K a o) ref =ᶠ[𝓝 x] 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ y ∈ closure Ω, K a o y = c • u y) ∧
      StrongQS Ω B p (fun y => c * ψ y) (K a o) ∧ Killing Ω (K a o) := by
  have hb := smoothAt_of_near he.smoothB (subset_closure hx)
  have fields := tokamak_pushforward_field_jet hc hb hr chart push
  have flat := tokamak_reference_jet_flat_rotation hb hr fields comm
  have vanish := analytic_rotation_flat_on_closure ho he ana hx flat
  apply analytic_commuting_rotation_scaled_output ho he hq ana ha
  intro y hy
  have zero := vanish (subset_closure hy)
  have dK : fderiv ℝ (K a o) y = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const o)).fderiv
  change fderiv ℝ B y (K a o y) - fderiv ℝ (K a o) y (B y) = 0 at zero
  rw [dK] at zero
  exact sub_eq_zero.mp zero

#print axioms tokamak_pushforward_field_jet
#print axioms tokamak_reference_jet_flat_rotation
#print axioms analytic_tokamak_chart_gives_output
/-- Three flat scalar displacements in the local cylindrical chart give the
identity Cartesian jet. The inverse coordinate map is only used near the mark.
The frame sends the radial, azimuthal, and vertical coefficients, in that order,
to their Euclidean displacement in physical space. -/
theorem tokamak_cylindrical_chart_identity_jet {H : Field} {x : V}
    {coord : V → ℝ × (ℝ × ℝ)} {frame : ℝ → (ℝ × (ℝ × ℝ)) →L[ℝ] V}
    {r f z : ℝ × (ℝ × ℝ) → ℝ}
    (hc : ContDiffAt ℝ ∞ coord x) (hf : ContDiffAt ℝ ∞ frame (coord x).1)
    (hr : ContDiffAt ℝ ∞ r (coord x)) (ht : ContDiffAt ℝ ∞ f (coord x))
    (hz : ContDiffAt ℝ ∞ z (coord x))
    (rflat : ∀ n, iteratedFDeriv ℝ n r (coord x) = 0)
    (fflat : ∀ n, iteratedFDeriv ℝ n f (coord x) = 0)
    (zflat : ∀ n, iteratedFDeriv ℝ n z (coord x) = 0)
    (displacement : H =ᶠ[𝓝 x] fun y =>
      y + frame (coord y).1 (r (coord y), f (coord y), z (coord y))) :
    ContDiffAt ℝ ∞ H x ∧ ftaylorSeries ℝ H x = ftaylorSeries ℝ id x := by
  let E := ℝ × (ℝ × ℝ)
  let coeff : E → E := fun q => (r q, f q, z q)
  have scalarJet (s : E → ℝ) (h : ∀ n, iteratedFDeriv ℝ n s (coord x) = 0) :
      ftaylorSeries ℝ s (coord x) = ftaylorSeries ℝ (fun _ : E => (0 : ℝ)) (coord x) := by
    funext n
    change iteratedFDeriv ℝ n s _ = iteratedFDeriv ℝ n (fun _ : E => (0 : ℝ)) _
    simp only [h, iteratedFDeriv_zero_fun, Pi.zero_apply]
  have smoothCoeff : ContDiffAt ℝ ∞ coeff (coord x) := hr.prodMk (ht.prodMk hz)
  have pair := jets_pair ht contDiffAt_const hz contDiffAt_const
    (scalarJet _ fflat) (scalarJet _ zflat)
  have coeffJet : ftaylorSeries ℝ coeff (coord x) =
      ftaylorSeries ℝ (fun _ : E => (0 : E)) (coord x) :=
    jets_pair hr contDiffAt_const (ht.prodMk hz) contDiffAt_const (scalarJet _ rflat) pair
  have scalarPull := jets_comp hc hc smoothCoeff contDiffAt_const rfl coeffJet
  have smoothFrame : ContDiffAt ℝ ∞ (fun y => frame (coord y).1) x :=
    hf.comp x (contDiffAt_fst.comp x hc)
  have smoothPull := smoothCoeff.comp x hc
  have dispJet := jets_apply smoothFrame smoothFrame smoothPull contDiffAt_const rfl scalarPull
  let offset : V → V := fun y => frame (coord y).1 (coeff (coord y))
  have zeroJet : ftaylorSeries ℝ offset x = ftaylorSeries ℝ (fun _ : V => (0 : V)) x := by
    simpa [offset, Function.comp_def] using dispJet
  have smoothOffset : ContDiffAt ℝ ∞ offset x := smoothFrame.clm_apply smoothPull
  have hid : ContDiffAt ℝ ∞ (id : V → V) x := contDiffAt_id
  have sumJet := jets_pair hid hid smoothOffset contDiffAt_const rfl zeroJet
  have add : ContDiff ℝ ∞ (fun q : V × V => q.1 + q.2) := contDiff_fst.add contDiff_snd
  have total := jets_comp (hid.prodMk smoothOffset) (hid.prodMk contDiffAt_const)
    add.contDiffAt add.contDiffAt sumJet (congrArg (ftaylorSeries ℝ _) (jets_value sumJet))
  refine ⟨(hid.add smoothOffset).congr_of_eventuallyEq displacement, ?_⟩
  exact (jets_of_germ displacement).trans (by simpa [Function.comp_def, offset, coeff] using total)

#print axioms tokamak_cylindrical_chart_identity_jet
end QSR.Target
