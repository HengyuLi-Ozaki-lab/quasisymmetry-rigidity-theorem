import QSR.Release2.mb.complete_surface

noncomputable section
namespace QSR.CommutingFlows
open QSR.LocalJet QSR.Target Set Metric Filter Function
open scoped ContDiff Topology NNReal

private theorem forward_bound {X : Field} {L : ℝ≥0} (lip : LipschitzWith L X)
    {f g : ℝ → V} (df : ∀ t, HasDerivAt f (X (f t)) t) (dg : ∀ t, HasDerivAt g (X (g t)) t)
    {a : ℝ} (ha : 0≤a) : dist (f a) (g a) ≤ dist (f 0) (g 0)*Real.exp (L*a) := by
  have bound := dist_le_of_trajectories_ODE (a:=0) (b:=a) (v:=fun _ => X) (fun _ => lip)
    (HasDerivAt.continuousOn (fun t _ => df t)) (fun t _ => (df t).hasDerivWithinAt)
    (HasDerivAt.continuousOn (fun t _ => dg t)) (fun t _ => (dg t).hasDerivWithinAt) le_rfl a ⟨ha,le_rfl⟩
  simpa only [sub_zero] using bound

/-- Two complete trajectories differ by at most the Grönwall bound in either
time direction. The same Lipschitz constant applies to the reversed field. -/
theorem global_flow_distance {X : Field} (F : GlobalFlow X) {L : ℝ≥0} (lip : LipschitzWith L X)
    (x y : V) (t : ℝ) : dist (F.atTime t x) (F.atTime t y)≤dist x y * Real.exp (L*|t|) := by
  rcases le_total 0 t with ht|ht
  · simpa [F.zero,abs_of_nonneg ht] using forward_bound lip (F.velocity x) (F.velocity y) ht
  · let Z := fun z : V => -X z
    have lips : LipschitzWith L Z := LipschitzWith.of_dist_le_mul (fun z w => by simpa [Z] using lip.dist_le_mul z w)
    have d (z : V) (s : ℝ) : HasDerivAt (fun q => F.atTime (-q) z) (Z (F.atTime (-s) z)) s := by
      simpa [Z, Function.comp_def] using (F.velocity z (-s)).scomp s (hasDerivAt_neg s)
    simpa [F.zero,abs_of_nonpos ht] using forward_bound lips (d x) (d y) (neg_nonneg.mpr ht)

/-- The complete flow is jointly continuous in real time and ambient initial
point. On compactly supported C∞ fields its Lipschitz premise is automatic. -/
theorem global_flow_continuous {X : Field} (F : GlobalFlow X) (smooth : ContDiff ℝ ∞ X)
    (compact : HasCompactSupport X) : Continuous (fun q : ℝ × V => F.atTime q.1 q.2) := by
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact smooth (by simp)
  apply continuous_iff_continuousAt.mpr
  intro q
  let upper := fun z : ℝ × V => dist z.2 q.2 * Real.exp (L*|z.1|) + dist (F.atTime z.1 q.2) (F.atTime q.1 q.2)
  have temporal : ContinuousAt (fun z : ℝ × V => F.atTime z.1 q.2) q :=
    (F.velocity q.2 q.1).continuousAt.comp continuousAt_fst
  have control : ContinuousAt upper q :=
    (((continuousAt_snd.dist continuousAt_const).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_fst.abs)))).add
        (temporal.dist continuousAt_const)
  have zero : upper q=0 := by simp [upper]
  have cap : ∀ z : ℝ × V, dist (F.atTime z.1 z.2) (F.atTime q.1 q.2)≤upper z := fun z =>
    (dist_triangle _ (F.atTime z.1 q.2) _).trans (add_le_add_right (global_flow_distance F lip _ _ _) _)
  change Tendsto _ (𝓝 q) (𝓝 _)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (zero ▸ control.tendsto)
    (fun _ => dist_nonneg) cap

/-- The actual restricted flow inherits the original Eulerian ODE, including
all negative times, and is jointly continuous as a map into the whole level. -/
theorem global_flow_on_level {X B : Field} (F : GlobalFlow X) (smooth : ContDiff ℝ ∞ X)
    (compact : HasCompactSupport X) {S : Set V} (same : ∀ x∈S, X =ᶠ[𝓝 x] B)
    (invariant : ∀ t,MapsTo (F.atTime t) S S) :
    ∃ f : ℝ → S → S, Continuous (fun q : ℝ × S => f q.1 q.2) ∧
      (∀ x, f 0 x=x) ∧ (∀ s t x, f (s+t) x=f s (f t x)) ∧
      ∀ (x:S) t, HasDerivAt (fun s => (f s x : V)) (B (f t x)) t := by
  let f (t : ℝ) (x : S) : S := ⟨F.atTime t x,invariant _ x.2⟩
  refine ⟨f,?_,fun x => Subtype.ext (F.zero x),fun s t x => Subtype.ext (F.add x s t).symm,?_⟩
  · apply Continuous.subtype_mk
    exact (global_flow_continuous F smooth compact).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · intro x t
    exact (same _ (f t x).property).self_of_nhds ▸ F.velocity x t

/-- Complete continuous flow of the *original* field on a physical level. -/
structure SurfaceFlow (S : Set V) (X : Field) where
  atTime : ℝ → S → S
  continuous : Continuous (fun q : ℝ × S => atTime q.1 q.2)
  zero : ∀ x, atTime 0 x=x
  add : ∀ t s x, atTime (t+s) x=atTime t (atTime s x)
  velocity : ∀ (x:S) t, HasDerivAt (fun s => (atTime s x : V)) (X (atTime t x)) t

/-- Existence, two-sided real time, composition, joint continuity and the
original ambient ODE all hold on each entire interior regular surface. -/
theorem strongQS_complete_surface_flows {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (iz : z∈Ω) (rz : grad ψ z≠0) :
    let S := {x∈closure Ω | ψ x=ψ z}
    Nonempty (SurfaceFlow S B) ∧ Nonempty (SurfaceFlow S u) := by
  obtain ⟨X,Y,sx,cx,sy,cy,germs,FB,FU,iB,iu⟩ := physical_field_pair_complete ho he hq iz rz
  obtain ⟨f,fc,f0,fa,fv⟩ := global_flow_on_level FB sx cx (fun x hx => (germs x hx).1) iB
  obtain ⟨g,gc,g0,ga,gv⟩ := global_flow_on_level FU sy cy (fun x hx => (germs x hx).2) iu
  exact ⟨⟨⟨f,fc,f0,fa,fv⟩⟩,⟨⟨g,gc,g0,ga,gv⟩⟩⟩

#print axioms global_flow_distance
#print axioms global_flow_continuous
#print axioms global_flow_on_level
#print axioms strongQS_complete_surface_flows
end QSR.CommutingFlows
