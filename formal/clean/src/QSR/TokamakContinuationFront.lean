import QSR.TokamakSmoothCircleTheorem
import QSR.TokamakLocalFluxOutput
import QSR.TokamakFrontJets
import QSR.RegularFluxRotation

/-! The local Killing output for the smooth circular magnetic axis and the
first regular obstruction to extending the two physical symmetry identities. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation Filter Set Matrix
open scoped Topology ContDiff

/-- A genuine flux core, its closed-domain proportionality, and its original
strong-QS and Killing output use only the smooth circular input. -/
theorem strongQS_smooth_circular_flux_core {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ∃ (c α ρ : ℝ), c≠0 ∧ 0<ρ ∧ let D := Ω ∩ {x : V | |ψ x-α|<ρ}
      IsOpen D ∧ (∀ x∈closure Ω, grad ψ x=0 → x∈D) ∧ closure D ⊆ Ω ∧
      (∃ b : ℝ, ∀ x∈frontier D, ψ x=b) ∧ (∀ x∈closure D, K v o x=c • u x) ∧
      StrongQS D B p (fun x => c*ψ x) (K v o) ∧ Killing D (K v o) :=
  tokamak_flux_core_killing_output_of_tube ho he hq vn (strongQS_smooth_circular_axis_tube ho he hq vn rp circle)

/-- If either symmetry defect fails even at a single point of the closed
physical domain, one finds an interior regular point with no simultaneous zero
neighbourhood although the entire strict inner flux sublevel has zero germs. -/
theorem strongQS_smooth_circular_first_front {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (fail : ∃ y∈closure Ω, variation (K v o) B y ≠ 0 ∨ act (K v o) ψ y ≠ 0) :
    let S := {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}
    ∃ (a : ℝ) (z : V), z∈Ω ∧ grad ψ z≠0 ∧ 0 < |ψ z-a| ∧ S ∉ 𝓝 z ∧
      (∀ x∈closure Ω, grad ψ x=0 → ψ x=a) ∧
      (∀ x∈closure Ω, |ψ x-a| < |ψ z-a| → S ∈ 𝓝 x) := by
  classical
  intro S
  let U := Ω ∩ interior S
  have op : IsOpen U := ho.isOpen.inter isOpen_interior
  have tube := strongQS_smooth_circular_axis_tube ho he hq vn rp circle
  obtain ⟨ε,ep,comm⟩ := tube
  obtain ⟨c,a,ρ,_,_,Dopen,axes,_,_,ratio,_,_⟩ := strongQS_smooth_circular_flux_core ho he hq vn rp circle
  have smoothK : ContDiff ℝ ∞ (K v o) := (crossCLM v).contDiff.comp (contDiff_id.sub contDiff_const)
  have covers (x : V) (hx : x∈closure Ω) (zero : grad ψ x=0) : x∈U := by
    have inD := axes x hx zero
    have sq : Continuous (fun y : V => (y-x) ⬝ᵥ (y-x)) :=
      (dotCLM.continuous.comp (continuous_id.sub continuous_const)).clm_apply (continuous_id.sub continuous_const)
    have nb : ∀ᶠ y in 𝓝 x, (y-x) ⬝ᵥ (y-x)<ε^2 :=
      sq.continuousAt.eventually (Iio_mem_nhds (by simpa using sq_pos_of_pos ep))
    refine ⟨inD.1,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Dopen.mem_nhds inD,nb] with y hy close
    refine ⟨(comm x hx zero y close.le).2,?_⟩
    change fderiv ℝ ψ y (K v o y) = 0
    rw [ratio y (subset_closure hy),map_smul,←eval_grad,←hq.crossEq y hy.1,dot_cross_self,smul_zero]
  have misses : ¬Ω⊆U := by
    intro covered
    obtain ⟨y,hy,bad⟩ := fail
    have sb := smoothAt_of_near he.smoothB hy
    have sf := smoothAt_of_near hq.flux.smoothFlux hy
    have sk := smoothK.contDiffAt (x:=y)
    have cw : ContinuousAt (variation (K v o) B) y :=
      (((sb.fderiv_right (m:=∞) (by simp)).clm_apply sk).sub ((sk.fderiv_right (m:=∞) (by simp)).clm_apply sb)).continuousAt
    have cf : ContinuousAt (act (K v o) ψ) y := ((sf.fderiv_right (m:=∞) (by simp)).clm_apply sk).continuousAt
    have ins {x} (xx : x∈Ω) : x∈S := interior_subset (covered xx).2
    have w : variation (K v o) B y=0 := tendsto_nhds_unique_of_frequently_eq cw continuousAt_const
      ((mem_closure_iff_frequently.mp hy).mono fun x hx => (ins hx).1)
    have d : act (K v o) ψ y=0 := tendsto_nhds_unique_of_frequently_eq cf continuousAt_const
      ((mem_closure_iff_frequently.mp hy).mono fun x hx => (ins hx).2)
    exact bad.elim (fun h => h w) (fun h => h d)
  obtain ⟨a',z,inside,out,regular,pos,axis,lower⟩ := tokamak_first_regular_front ho hq.flux op covers misses
  refine ⟨a',z,inside,regular,pos,fun germ => out ⟨inside,mem_interior_iff_mem_nhds.mpr germ⟩,axis,?_⟩
  exact fun x hx lt => mem_interior_iff_mem_nhds.mp (lower x hx lt).2

/-- All global magnetic and flux invariance follows once the two physical
identities propagate across a regular first flux front. -/
theorem strongQS_smooth_circle_invariance_of_regular_extension {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (extend : ∀ (a : ℝ) (z : V), z∈Ω → grad ψ z≠0 → 0 < |ψ z-a| →
      (∀ x∈closure Ω, grad ψ x=0 → ψ x=a) →
      (∀ x∈closure Ω, |ψ x-a| < |ψ z-a| →
        {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0} ∈ 𝓝 x) →
      {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0} ∈ 𝓝 z) :
    ∀ y∈closure Ω, variation (K v o) B y=0 ∧ act (K v o) ψ y=0 := by
  classical
  intro y hy
  by_contra no
  have fail : ∃ z∈closure Ω, variation (K v o) B z≠0 ∨ act (K v o) ψ z≠0 := by
    refine ⟨y,hy,?_⟩
    by_cases van : variation (K v o) B y=0
    · exact Or.inr (fun eqn => no ⟨van,eqn⟩)
    exact Or.inl van
  obtain ⟨a,z,hz,reg,pos,stops,critical,inner⟩ :=
    strongQS_smooth_circular_first_front ho he hq vn rp circle fail
  exact stops (extend a z hz reg pos critical inner)

/-- A putative first failure supplies a nonempty compact *whole physical
level*, all one-sided Cartesian jets, and a uniform nonfixed rotation band. -/
theorem strongQS_smooth_circular_stopping_surface {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (fail : ∃ y∈closure Ω, variation (K v o) B y ≠ 0 ∨ act (K v o) ψ y ≠ 0) :
    let G := {y : V | variation (K v o) B y=0 ∧ act (K v o) ψ y=0}
    ∃ (a : ℝ) (z : V), let S := {x ∈ closure Ω | ψ x=ψ z}
      z∈S ∧ G∉𝓝 z ∧ IsCompact S ∧ S⊆Ω ∧ (∀ x∈S, grad ψ x≠0) ∧
      0 < |ψ z-a| ∧ (∀ x∈closure Ω, |ψ x-a| < |ψ z-a| → G∈𝓝 x) ∧
      (∀ x∈S, ∀ n : ℕ, iteratedFDeriv ℝ n (variation (K v o) B) x=0 ∧ iteratedFDeriv ℝ n (act (K v o) ψ) x=0) ∧
      ∃ η : ℝ, 0<η ∧ ∀ x∈closure Ω, |ψ x-ψ z|<η → η≤‖K v o x‖ := by
  classical
  intro G
  obtain ⟨a,z,hz,reg,pos,stops,ax,lower⟩ := strongQS_smooth_circular_first_front ho he hq vn rp circle fail
  refine ⟨a,z,?_⟩
  intro S
  obtain ⟨_,b,_,ends⟩ := tokamak_flux_endpoints ho hq.flux
  have znb : ψ z≠b := fun h => ((ends z (subset_closure hz)).2.1.mp h).2 (ho.isOpen.interior_eq.symm ▸ hz)
  have nb (x) (hx : x∈frontier Ω) : ψ x≠ψ z := fun eqn => znb (eqn.symm.trans ((ends x hx.1).2.1.mpr hx))
  have inner : S⊆Ω := by
    intro x hx
    by_contra miss
    exact nb x ⟨hx.1,by simpa [ho.isOpen.interior_eq] using miss⟩ hx.2
  have regS (x) (hx : x∈S) : grad ψ x≠0 := fun zero =>
    (sub_ne_zero.mp (abs_pos.mp pos)) (hx.2.symm.trans (ax x hx.1 zero))
  have compact : IsCompact S := by
    let m := closure Ω
    let f := m.restrict ψ
    have cf : Continuous f := continuousOn_iff_continuous_restrict.mp
      (fun y hy => (smoothAt_of_near hq.flux.smoothFlux hy).continuousAt.continuousWithinAt)
    letI : CompactSpace m := isCompact_iff_compactSpace.mp ho.bounded.isCompact_closure
    have cpt := (isClosed_singleton (x:=ψ z)).preimage cf |>.isCompact.image (continuous_subtype_val (p:=fun y => y∈m))
    have image : (Subtype.val '' (f ⁻¹' {ψ z}))=S := by
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,hw⟩
      · intro hx
        exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    exact image ▸ cpt
  have jets (x) (hx : x∈S) := tokamak_flux_defect_jets_on_level (a:=v) (o:=o) ho he hq pos ax
    (fun y hy lt => show y∈G from mem_of_mem_nhds (lower y (subset_closure hy) lt)) x (inner hx) (by rw [hx.2])
  have van (x) (hx : x∈S) : variation (K v o) B x=0 ∧ act (K v o) ψ x=0 := by
    obtain ⟨w,d⟩ := jets x hx 0
    exact ⟨norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm w),
      norm_eq_zero.mp (by simpa only [norm_iteratedFDeriv_zero,norm_zero] using congrArg norm d)⟩
  have band := regular_flux_rotation_band ho he hq.flux vn nb
    (fun x xi eq => regS x ⟨subset_closure xi,eq⟩)
    (fun x xi eq => (van x ⟨subset_closure xi,eq⟩).2)
    (fun x xi eq => sub_eq_zero.mp ((van x ⟨subset_closure xi,eq⟩).1))
  exact ⟨⟨subset_closure hz,rfl⟩,stops,compact,inner,regS,pos,lower,jets,band⟩

#print axioms strongQS_smooth_circular_stopping_surface
#print axioms strongQS_smooth_circle_invariance_of_regular_extension
#print axioms strongQS_smooth_circular_flux_core
#print axioms strongQS_smooth_circular_first_front
end QSR.Target
