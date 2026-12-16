import Collar
import QSR.Release2.ma.t2_interface_laplacian
import QSR.Release2.mb.regular_surface

/-! CROSSING (1) on a neighborhood of an entire regular level. One
constant works for every rotation, without any prior field symmetry. -/
noncomputable section
namespace QSR.Source
open QSR.Target QSR.LocalJet QSR.Current QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.TokamakInterfaceLaplacian Filter Set Matrix MeasureTheory
open scoped Topology ContDiff
open private physical_coefficients from QSR.Release2.ma.t2_interface_laplacian

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x : V}

def size (U : Target.Field) (y : V) := ‖(fieldJet U y).trace‖ + ‖current U y‖

def Controlled (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (c : ℝ) (y : V) : Prop :=
  y ∈ Ω ∧ grad ψ y ≠ 0 ∧ ∀ a o : V,
    let U := corrected (K a o) B p
    let δ := act (K a o) ψ
    act B δ y = -(U y ⬝ᵥ grad ψ y) ∧ size U y ≤ c * (‖U y‖ + ‖δ y‖)

theorem Controlled.enlarge {c d : ℝ} (h : Controlled Ω B p ψ c x) (e : c ≤ d) :
    Controlled Ω B p ψ d x := by
  refine ⟨h.1,h.2.1,fun a o => ⟨(h.2.2 a o).1,?_⟩⟩
  exact (h.2.2 a o).2.trans (mul_le_mul_of_nonneg_right e (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem local_control (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ y in 𝓝 x, Controlled Ω B p ψ c y := by
  obtain ⟨P,_,prof⟩ := strongQS_regular_interface_profiles ho he hq
  obtain ⟨C,patch⟩ := prof x hx reg
  obtain ⟨d,v,A,H,all⟩ := physical_coefficients ho he hq patch
  obtain ⟨_,dd,dv,da,dh,_⟩ := all.self_of_nhds
  let R := fun y => ‖d y‖ + ‖v y‖ + ‖A y‖ + ‖H y‖
  have rc : ContinuousAt R x := ((dd.continuousAt.norm.add dv.continuousAt.norm).add
    da.continuousAt.norm).add dh.continuousAt.norm
  have gc : ContinuousAt (grad ψ) x := coordGradient.continuous.continuousAt.comp
    (((smoothAt_of_near hq.flux.smoothFlux (subset_closure hx)).fderiv_right (m:=∞) (by simp)).continuousAt)
  refine ⟨R x+1,by unfold R; exact le_add_of_nonneg_left (by positivity),?_⟩
  filter_upwards [all,patch.eventually_nhds,gc.eventually_ne reg,
    rc.eventually (gt_mem_nhds (show R x < R x+1 by linarith))] with y h pr gy ry
  obtain ⟨iy,_,_,_,_,id⟩ := h
  refine ⟨iy,gy,?_⟩
  intro a o U δ
  refine ⟨(tokamak_regular_div_curl_transport ho he hq pr a o).1,?_⟩
  have hd : (fieldJet U y).trace = d y*δ y + A y (U y) := (id a o).1
  have hv : current U y = δ y • v y + H y (U y) := (id a o).2
  rw [size,hd,hv]
  have da₀ := (norm_add_le (d y*δ y) (A y (U y))).trans
    (add_le_add (norm_mul_le _ _) ((A y).le_opNorm (U y)))
  have dh₀ := (norm_add_le (δ y • v y) (H y (U y))).trans
    (add_le_add (norm_smul_le _ _) ((H y).le_opNorm (U y)))
  refine (add_le_add da₀ dh₀).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_of_lt ry) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  change _ ≤ R y * _
  have r1 : ‖d y‖ + ‖v y‖ ≤ R y :=
    (le_add_of_nonneg_right (norm_nonneg (A y))).trans (le_add_of_nonneg_right (norm_nonneg _))
  have r2 : ‖A y‖ + ‖H y‖ ≤ R y := by
    unfold R
    linarith [norm_nonneg (d y),norm_nonneg (v y)]
  nlinarith only [mul_le_mul_of_nonneg_right r1 (norm_nonneg (δ y)),
    mul_le_mul_of_nonneg_right r2 (norm_nonneg (U y))]

theorem compact_control (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {S : Set V} (hs : IsCompact S) (inside : S ⊆ Ω) (reg : ∀ x ∈ S, grad ψ x ≠ 0) :
    ∃ (c : ℝ) (W : Set V), 1 ≤ c ∧ IsOpen W ∧ S ⊆ W ∧ ∀ y ∈ W, Controlled Ω B p ψ c y := by
  apply hs.induction_on (p:=fun E => ∃ (c : ℝ) (W : Set V), 1 ≤ c ∧ IsOpen W ∧ E ⊆ W ∧
    ∀ y ∈ W, Controlled Ω B p ψ c y)
  · exact ⟨1,∅,le_rfl,isOpen_empty,Subset.rfl,fun y h => h.elim⟩
  · rintro _ _ le ⟨c,W,cp,wo,sub,ctr⟩
    exact ⟨c,W,cp,wo,le.trans sub,ctr⟩
  · rintro _ _ ⟨c,W,cp,wo,sub,ctr⟩ ⟨d,U,_,uo,sub',ctr'⟩
    refine ⟨max c d,W ∪ U,cp.trans (le_max_left _ _),wo.union uo,union_subset_union sub sub',?_⟩
    rintro y (hy|hy)
    · exact (ctr y hy).enlarge (le_max_left _ _)
    · exact (ctr' y hy).enlarge (le_max_right _ _)
  · intro y hy
    obtain ⟨c,cp,near⟩ := local_control ho he hq (inside hy) (reg y hy)
    obtain ⟨W,s,wo,wy⟩ := mem_nhds_iff.mp near
    exact ⟨W,mem_nhdsWithin_of_mem_nhds (wo.mem_nhds wy),c,W,cp,wo,Subset.rfl,fun _ h => s h⟩

theorem regular_level_control (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (reg : grad ψ x ≠ 0) :
    ∃ (c : ℝ) (W : Set V), 1 ≤ c ∧ IsOpen W ∧ {y ∈ closure Ω | ψ y = ψ x} ⊆ W ∧
      ∀ y ∈ W, Controlled Ω B p ψ c y := by
  obtain ⟨h,i,r⟩ := tokamak_regular_level_geometry ho hq.flux hx reg
  exact compact_control ho he hq h i r

end QSR.Source
