import QSR.Release2.a1.flux_coefficient
import QSR.Release2.a1.integrated_rotation

noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport Set Matrix Filter
open scoped ContDiff Topology Manifold

/-- The regular interior flux values form an open set. -/
private theorem regular_values_open {Ω : Set V} {B : Field} {p ψ : Scalar} (ho : Domain Ω)
    (f : Flux Ω B p ψ) :
    IsOpen (ψ '' {x∈Ω | grad ψ x≠0}) := by
  have cg : ContinuousOn (grad ψ) Ω := fun x hx => (coordGradient.contDiff.contDiffAt.comp x
    ((smoothAt_of_near f.smoothFlux (subset_closure hx)).fderiv_right (m:=∞) (by simp))).continuousAt.continuousWithinAt
  have op : IsOpen {x∈Ω | grad ψ x≠0} := cg.isOpen_inter_preimage ho.isOpen isOpen_ne
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let L := fderiv ℝ ψ x
  have nl : L.toLinearMap ≠ 0 := by
    intro zero
    apply hx.2
    funext i
    exact LinearMap.congr_fun zero (basisVec i)
  have sur := Module.Dual.range_eq_top_of_ne_zero nl
  have nh := ((smoothAt_of_near f.smoothFlux (subset_closure hx.1)).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj sur
  rw [←nh]
  exact image_mem_map (op.mem_nhds hx)

/-- An arbitrary choice of representatives is smooth on the regular interior
range, since the physical ratio is constant on every such complete level. -/
private theorem regular_profile {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} (inv : ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0) :
    ∃ P : ℝ → ℝ, ContDiffOn ℝ ∞ P (ψ '' {x∈Ω | grad ψ x≠0}) ∧
      ∀ x∈Ω, grad ψ x≠0 → P (ψ x)=rotationFluxCoefficient B ψ a o x := by
  classical
  let D := {x∈Ω | grad ψ x≠0}
  let g := rotationFluxCoefficient B ψ a o
  let P := fun s => if h : s∈ψ '' D then g h.choose else 0
  have val (x : V) (hx : x∈D) : P (ψ x)=g x := by
    let mem : ψ x∈ψ '' D := ⟨x,hx,rfl⟩
    simp only [P,dif_pos mem]
    exact rotationFluxCoefficient_level ho he q inv hx.1 hx.2 _ (subset_closure mem.choose_spec.1.1) mem.choose_spec.2
  refine ⟨P,?_,fun x hx reg => val x ⟨hx,reg⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  have dx := smoothAt_of_near q.flux.smoothFlux (subset_closure hx.1)
  have dg := coordGradient.contDiff.contDiffAt.comp x (dx.fderiv_right (m:=∞) (by simp))
  have dn : fderiv ℝ ψ x≠0 := by
    intro zero
    apply hx.2
    ext i
    simp [grad,zero]
  have same : g =ᶠ[𝓝 x] P ∘ ψ := by
    filter_upwards [ho.isOpen.mem_nhds hx.1,dg.continuousAt.eventually_ne hx.2] with y hy nz
    exact (val y ⟨hy,nz⟩).symm
  exact (QSR.RegularProfile.contDiffAt_of_factor (by simp)
    (rotationFluxCoefficient_smooth he q.flux (subset_closure hx.1) hx.2) dx dn same).contDiffWithinAt

/-- Glue a uniform axis value, the interior ratio, and a one-sided wall
representative. Outside the physical range the selection may take any value. -/
theorem circular_rotation_profile_from_wall_germ {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} {R₂ : ℝ} (ha : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂)
    (inv : ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0)
    (wall : ∀ x∈frontier Ω, ∃ G : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (ψ x), ContDiffAt ℝ ∞ G t) ∧
      ∀ᶠ s in 𝓝 (ψ x), ∀ y∈Ω, ψ y=s → ∃ z∈Ω, ψ z=s ∧ G s=rotationFluxCoefficient B ψ a o z) :
    ∃ A : ℝ→ℝ, ContDiff ℝ ∞ A ∧
      (∀ x∈closure Ω, B x ×₃ K a o x=A (ψ x) • grad ψ x) ∧
      ∀ x∈closure Ω, grad ψ x=0 → A (ψ x)≠0 := by
  classical
  let g := rotationFluxCoefficient B ψ a o
  let D := {x∈Ω | grad ψ x≠0}
  obtain ⟨P,smP,pval⟩ := regular_profile ho he q inv
  obtain ⟨α,b,ab,ends⟩ := tokamak_flux_endpoints ho q.flux
  obtain ⟨c,t,ρ,cn,_,_,axisIn,_,_,near,_⟩ := strongQS_smooth_circular_flux_core ho he q ha rp circle
  obtain ⟨γ,_,inside,crit,_⟩ := q.flux.axis
  have cx := subset_closure (inside (mem_range_self 0))
  have axisCrit := (crit _ cx).2 (mem_range_self 0)
  have critVal := (ends _ cx).1.mpr axisCrit
  have r : |α-t|<ρ := critVal ▸ (axisIn _ cx axisCrit).2
  have zone : {s : ℝ | |s-t|<ρ}∈𝓝 α := (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds r
  have gaxis (y : V) (hy : y∈D) (close : |ψ y-t|<ρ) : g y=c := by
    have prop := near y (subset_closure (show y∈Ω ∩ {z : V | |ψ z-t|<ρ} from ⟨hy.1,close⟩))
    have val := rotationFluxCoefficient_factor (a:=a) (o:=o) hy.2 (q.flux.fieldTangent y hy.1)
      (inv y (subset_closure hy.1)).2
    rw [prop,map_smul,q.crossEq y hy.1] at val
    have zero : (c-g y) • grad ψ y=0 := by rw [sub_smul]; exact sub_eq_zero.mpr val
    exact (sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right hy.2)).symm
  let T := fun s : ℝ => {v : ℝ | (s=α → v=c) ∧ ∀ y∈D, ψ y=s → v=g y}
  have conv (s : ℝ) : Convex ℝ (T s) := by
    intro d hd e he w₁ μ _ _ sum
    have combo {b : ℝ} (h1 : d=b) (h2 : e=b) : w₁ • d+μ • e=b := by rw [h1,h2,←add_smul,sum,one_smul]
    exact ⟨fun h => combo (hd.1 h) (he.1 h),fun y hy h => combo (hd.2 y hy h) (he.2 y hy h)⟩
  have cp : ContinuousOn ψ (closure Ω) := fun y hy =>
    (smoothAt_of_near q.flux.smoothFlux hy).continuousAt.continuousWithinAt
  have closed := (ho.bounded.isCompact_closure.image_of_continuousOn cp).isClosed
  have hloc (s : ℝ) : ∃ U∈𝓝 s, ∃ G : ℝ → ℝ, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ G U ∧ ∀ t∈U, G t∈T t := by
    by_cases isAxis : s=α
    · subst s
      exact ⟨_,zone,fun _ => c,contMDiffOn_const,fun t ht => ⟨fun _ => rfl,fun y hy same =>
        (gaxis y hy (same.symm ▸ ht)).symm⟩⟩
    by_cases isReal : s∈ψ '' closure Ω
    · obtain ⟨x,hx,rfl⟩ := isReal
      by_cases inΩ : x∈Ω
      · have reg : grad ψ x≠0 := fun z => isAxis ((ends x hx).1.mpr z)
        let U := ψ '' D
        have mem := (regular_values_open ho q.flux).mem_nhds (show ψ x∈U from ⟨x,⟨inΩ,reg⟩,rfl⟩)
        refine ⟨U,mem,P,smP.contMDiffOn,fun t ht => ⟨?_,fun y hy same => same ▸ pval y hy.1 hy.2⟩⟩
        obtain ⟨y,hy,rfl⟩ := ht
        exact fun eqn => False.elim (hy.2 ((ends _ (subset_closure hy.1)).1.mp eqn))
      · have fr : x∈frontier Ω := ⟨hx,by simpa only [ho.isOpen.interior_eq] using inΩ⟩
        obtain ⟨G,hs,choose⟩ := wall x fr
        have eg : ∀ᶠ t in 𝓝 (ψ x), ContDiffAt ℝ ∞ G t ∧ G t∈T t := by
          filter_upwards [hs,choose,isOpen_ne.mem_nhds isAxis] with v smooth witness away
          refine ⟨smooth,fun h => False.elim (away h),fun y hy same => ?_⟩
          obtain ⟨z,hz,lev,hG⟩ := witness y hy.1 same
          exact hG.trans (rotationFluxCoefficient_level ho he q inv hy.1 hy.2 z
            (subset_closure hz) (lev.trans same.symm))
        let N := {v : ℝ | ContDiffAt ℝ ∞ G v ∧ G v∈T v}
        have onN : ContDiffOn ℝ ∞ G N := fun t ht => ht.1.contDiffWithinAt
        exact ⟨N,eg,G,onN.contMDiffOn,fun t (ht : t∈N) => ht.2⟩
    · refine ⟨_,closed.isOpen_compl.mem_nhds isReal,fun _ => 0,contMDiffOn_const,fun t ht => ⟨?_,?_⟩⟩
      · exact fun h => False.elim (ht ⟨γ 0,cx,critVal.trans h.symm⟩)
      · exact fun y hy eqn => False.elim (ht ⟨y,subset_closure hy.1,eqn⟩)
  obtain ⟨A,hA⟩ := exists_smooth_forall_mem_convex_of_local 𝓘(ℝ) conv hloc
  have sm := A.contMDiff.contDiff
  refine ⟨A,sm,?_,fun x hx z => ((hA _).1 ((ends x hx).1.mpr z)).trans_ne cn⟩
  have common : EqOn (fun y => B y ×₃ K a o y) (fun y => A (ψ y) • grad ψ y) Ω := by
    intro y hy
    have m := subset_closure hy
    change B y ×₃ K a o y=A (ψ y) • grad ψ y
    by_cases z : grad ψ y=0
    · have prop := near y (subset_closure (axisIn y m z))
      simp [prop,map_smul,q.crossEq y hy,z]
    · rw [(hA _).2 y ⟨hy,z⟩ rfl]
      exact rotationFluxCoefficient_factor z (q.flux.fieldTangent y hy) (inv y m).2
  apply common.of_subset_closure _ _ subset_closure Subset.rfl
  · intro y hy
    exact ((crossCLM.contDiff.contDiffAt.comp y (smoothAt_of_near he.smoothB hy)).clm_apply
      (((crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt (x:=y))).continuousAt.continuousWithinAt
  · intro y hy
    have h := smoothAt_of_near q.flux.smoothFlux hy
    exact ((sm.contDiffAt.comp y h).smul (coordGradient.contDiff.contDiffAt.comp y
      (h.fderiv_right (m:=∞) (by simp)))).continuousAt.continuousWithinAt

#print axioms circular_rotation_profile_from_wall_germ
end QSR.Target
