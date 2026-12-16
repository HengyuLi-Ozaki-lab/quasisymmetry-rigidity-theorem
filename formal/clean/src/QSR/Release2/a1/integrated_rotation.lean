import QSR.Release2.a1.polar_mark
import QSR.Release2.w1.weak_relabel
import QSR.Release2.w1.integrating_factor

/-! Assemble the original Killing output from the smooth descended flux coefficient. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.WeakRelabel QSR.FluxTransport Set Matrix Filter
open scoped ContDiff Topology
open private primitive_of_smooth from QSR.Release2.w1.integrating_factor
open private scaled_flux from QSR.CanonicalOutput
open private rotation_kills rotation_smooth from QSR.Release2.md.coefficient

private theorem choose_coefficient_sign {S : Set ℝ} {A : ℝ → ℝ} (conn : IsPreconnected S)
    (cont : ContinuousOn A S) (nz : ∀ s∈S, A s≠0) :
    ∃ c : ℝ, c^2=1 ∧ ∀ t∈S, 0<c*A t := by
  by_cases allpos : ∀ t∈S, 0<A t
  · exact ⟨1,by norm_num,by simpa using allpos⟩
  push_neg at allpos
  obtain ⟨a,ha,low⟩ := allpos
  refine ⟨-1,by norm_num,?_⟩
  intro b hb
  have neg : A b<0 := by
    by_contra! hi
    obtain ⟨z,hz,eqn⟩ := conn.intermediate_value ha hb cont (show 0∈Icc (A a) (A b) from ⟨low,hi⟩)
    exact nz z hz eqn
  linarith

private theorem signed_primitive {S U : Set ℝ} {A : ℝ → ℝ} (closed : IsClosed S)
    (conn : IsPreconnected S) (op : IsOpen U) (sub : S⊆U) (sm : ContDiffOn ℝ ∞ A U)
    (nz : ∀ t∈S, A t≠0) : ∃ (c : ℝ) (G : ℝ → ℝ), c≠0 ∧ ContDiff ℝ ∞ G ∧
      (∀ t, 0<deriv G t) ∧ ∀ t ∈ S, c*deriv G t=A t := by
  obtain ⟨c,csq,hpos⟩ := choose_coefficient_sign conn (sm.continuousOn.mono sub) nz
  let P := fun t => c*A t
  have cp : ContDiffOn ℝ ∞ P U := contDiffOn_const.mul sm
  let V := U ∩ P ⁻¹' Ioi 0
  have ov : IsOpen V := cp.continuousOn.isOpen_inter_preimage op isOpen_Ioi
  have sv : S⊆V := fun t ht => ⟨sub ht,hpos t ht⟩
  have logSm : ContDiffOn ℝ ∞ (Real.log ∘ P) V := fun t ht =>
    ((Real.contDiffAt_log.mpr ht.2.ne').comp t (cp.contDiffAt (op.mem_nhds ht.1))).contDiffWithinAt
  obtain ⟨L,smL,Lval⟩ := smooth_extension_on_closed closed ov sv logSm
  obtain ⟨G,smG,der⟩ := primitive_of_smooth _ smL.exp
  refine ⟨c,G,fun zero => by simp [zero] at csq,smG,fun s => (der s).deriv ▸ Real.exp_pos _,?_⟩
  intro t ht
  rw [(der t).deriv,(Lval t ht).self_of_nhds,Function.comp_apply,Real.exp_log (hpos t ht)]
  rw [← mul_assoc,← sq,csq,one_mul]

/-- The profile may initially only be smooth near the closed range, and its
sign may be negative. Every original StrongQS field and every wall tangency
condition refer to the original domain. -/
theorem strongQS_closed_rotation_of_flux_profile {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a o : V} (ha : a≠0) (comm : ∀ x∈closure Ω, variation (K a o) B x=0)
    {A : ℝ → ℝ} (smooth : ∃ U : Set ℝ, IsOpen U ∧ ψ '' closure Ω⊆U ∧ ContDiffOn ℝ ∞ A U)
    (factor : ∀ x∈closure Ω, B x ×₃ K a o x=A (ψ x) • grad ψ x)
    (ax : ∀ x∈closure Ω, grad ψ x=0 → A (ψ x)≠0) :
    ∃ F : ℝ→ℝ, ContDiff ℝ ∞ F ∧ (StrictMono F ∨ StrictAnti F) ∧ (∀ t, deriv F t≠0) ∧
      (∀ t∈ψ '' closure Ω, deriv F t=A t) ∧
      StrongQS Ω B p (F ∘ ψ) (K a o) ∧ Killing Ω (K a o) ∧
      ∀ y∈frontier Ω, grad (F ∘ ψ) y≠0 ∧ ∀ ρ, DefinesBoundary Ω y ρ → fderiv ℝ ρ y (K a o y)=0 := by
  have nz : ∀ t∈ψ '' closure Ω, A t≠0 := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases z : grad ψ x=0
    · exact ax x hx z
    · obtain ⟨y,hy,same,mark⟩ := strongQS_rotation_cross_mark_on_closed_level ho he hq ha comm hx z
      exact fun az => mark (by rw [factor y hy,same,az,zero_smul])
  obtain ⟨U,op,sub,sm⟩ := smooth
  have cp : ContinuousOn ψ (closure Ω) := fun x hx =>
    (smoothAt_of_near hq.flux.smoothFlux hx).continuousAt.continuousWithinAt
  obtain ⟨c,G,cn,sg,pos,slope⟩ := signed_primitive (ho.bounded.isCompact_closure.image_of_continuousOn cp).isClosed
    (ho.isConnected.isPreconnected.closure.image ψ cp) op sub sm nz
  let F := fun t => c*G t
  have sd : ContDiff ℝ ∞ F := contDiff_const.mul sg
  have df (t : ℝ) : deriv F t=c*deriv G t := ((sg.differentiable (by simp) t).hasDerivAt.const_mul c).deriv
  have dval (t) (ht : t∈ψ '' closure Ω) : deriv F t=A t := (df t).trans (slope t ht)
  have mono : StrictMono F ∨ StrictAnti F := by
    rcases lt_or_gt_of_ne cn with n|p
    · exact Or.inr fun _ _ lt => mul_lt_mul_of_neg_left ((strictMono_of_deriv_pos pos) lt) n
    · exact Or.inl fun _ _ lt => mul_lt_mul_of_pos_left ((strictMono_of_deriv_pos pos) lt) p
  have flux : Flux Ω B p (F ∘ ψ) := scaled_flux ho (hq.flux.relabel sg pos) cn
  have sk : SmoothNear (closure Ω) (K a o) := ⟨univ,isOpen_univ,subset_univ _,(rotation_smooth a o).contDiffOn⟩
  have kill := rotation_kills a o Ω
  have strong : StrongQS Ω B p (F ∘ ψ) (K a o) := by
    refine ⟨flux,sk,?_,?_,?_,?_⟩
    · obtain ⟨γ,emb,inside,_⟩ := hq.flux.axis
      obtain ⟨t,h⟩ := exists_nonfixed_on_axis (o:=o) emb ha
      exact ⟨γ t,subset_closure (inside (mem_range_self t)),h⟩
    · intro x hx
      rw [←strain_trace,kill x (subset_closure hx),Matrix.trace_zero]
    · intro x hx
      have z := subset_closure hx
      rw [factor x z,weak_relabel_grad sd ((smoothAt_of_near hq.flux.smoothFlux z).differentiableAt (by simp)),
        dval (ψ x) ⟨x,z,rfl⟩]
    · intro x hx
      exact (killing_observations_on_open ho.isOpen Subset.rfl he sk kill
        (fun y hy => sub_eq_zero.mp (comm y (subset_closure hy))) hx).2.2
  exact ⟨F,sd,mono,fun t => (df t).trans_ne (mul_ne_zero cn (pos t).ne'),dval,strong,kill,
    fun _ hy => strongQS_boundary_regular_tangent ho strong hy⟩

#print axioms strongQS_closed_rotation_of_flux_profile
end QSR.Target
