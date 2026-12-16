import DCVector
import Transfer
import QSR.Release2.front_coupling.original_phase
noncomputable section
namespace QSR.DC
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.LocalJet QSR.Target
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.Current
open MeasureTheory Set Filter Metric Matrix
open scoped ContDiff Topology
set_option maxHeartbeats 1300000

variable {Ω L : Set V} {B U : Target.Field} {p ψ : Scalar} {a o w : V}

def level (Ω : Set V) (ψ : Scalar) (w : V) := {x ∈ closure Ω | ψ x=ψ w}

theorem physical_phase (ho : Domain Ω) (hf : Flux Ω B p ψ)
    (hw : w ∈ Ω) (rw : grad ψ w ≠ 0) {e : ℝ} (he : e ≠ 0) :
    ∃ (q : Smooth) (Z : Set V) (l T : ℝ), IsOpen Z ∧ level Ω ψ w ⊆ Z ∧ Z ⊆ Ω ∧
      0<l ∧ 1≤T ∧ (∀ x ∈ Z, q x = Real.exp (-l*(e*(ψ x-ψ w)))) ∧
      ∀ L : Set V, IsCompact L → L ⊆ Z → ∃ A : ℝ, 0<A ∧ FieldBound q L A T := by
  obtain ⟨ck,ins,nz⟩ := tokamak_regular_level_geometry ho hf hw rw
  let r := fun x => e*(ψ x-ψ w)
  have sm (x) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ r x :=
    contDiffAt_const.mul ((smoothAt_of_near hf.smoothFlux (subset_closure hx)).sub contDiffAt_const)
  obtain ⟨s,O,op,inc,inside,agree⟩ := extend_scalar_near_compact ho sm ck ins
  have zero (x) (hx : x ∈ level Ω ψ w) : s x=0 := by
    rw [agree (inc hx)]; simp [r,hx.2]
  have reg (x) (hx : x ∈ level Ω ψ w) : 0<gradSq s x := by
    have dg := ((smoothAt_of_near hf.smoothFlux hx.1).differentiableAt (by simp)).hasFDerivAt
    have ge : s.value =ᶠ[𝓝 x] r := (op.eventually_mem (inc hx)).mono fun _ h => agree h
    have ident (j : Fin 3) : D j s x = e * grad ψ x j := by
      change fderiv ℝ s.value x (basisVec j) = _
      rw [ge.fderiv_eq, ((dg.sub_const (ψ w)).const_mul e).fderiv]
      rfl
    have some : ∃ i, grad ψ x i ≠ 0 := by
      by_contra! z
      exact nz x hx (funext z)
    obtain ⟨i,hi⟩ := some
    simp only [gradSq,gradProd,total_val,mul_val,ident]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr (mul_ne_zero he hi)⟩
  obtain ⟨l,T,W,lp,tp,ow,sub,bound⟩ := field_phase s
    (show (level Ω ψ w).Nonempty from ⟨w,subset_closure hw,rfl⟩) ck zero reg
  refine ⟨expScale (-l) s,O ∩ W,l,T,op.inter ow,subset_inter inc sub,
    inter_subset_left.trans inside,lp,tp,?_,fun L hc h => bound L hc (h.trans inter_subset_right)⟩
  intro x hx
  change Real.exp (-l*s x) = _
  rw [agree hx.1]

theorem smooth_corrected (he : Equilibrium Ω B p) (a o : V) {x : V} (hx : x∈Ω) :
    ContDiffAt ℝ ∞ (corrected (K a o) B p) x := by
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have hb := smoothAt_of_near he.smoothB (subset_closure hx)
  have hp := smoothAt_of_near he.smoothP (subset_closure hx)
  have vc := ((hb.fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt).sub
    ((sk.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply hb)
  have pc := (hp.fderiv_right (m:=∞) (by simp)).clm_apply sk.contDiffAt
  have hc := (dotCLM.contDiff.contDiffAt.comp x hb).clm_apply hb
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero _ (subset_closure hx))
  exact vc.add ((pc.div hc hn).smul hb)

structure Cut (L : Set V) (U : Target.Field) (χ q : Smooth) (b : ℝ) : Prop where
  support : Small L χ
  smooth : ∀ x ∈ L, ContDiffAt ℝ ∞ U x
  outer : ∀ x ∈ L, b < q x → (χ.value =ᶠ[𝓝 x] fun _ => χ x) ∨ (U =ᶠ[𝓝 x] 0)

variable {χ q : Smooth} {b : ℝ}

def Cut.test (c : Cut L U χ q b) (i : Idx) : Smooth :=
  ⟨fun x => χ x*U x i,contDiff_iff_contDiffAt.mpr fun x => by
    by_cases h : x ∈ L
    · exact χ.regular.contDiffAt.mul
        ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Idx => ℝ) i).contDiff.contDiffAt.comp x
          (c.smooth x h))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (mt (@c.support x) h)] with y hy
    simp [hy]⟩

theorem Cut.small (c : Cut L U χ q b) (i : Idx) : Small L (c.test i) :=
  Set.Subset.trans (tsupport_mul_subset_left (f:=χ.value) (g:=fun x => U x i)) c.support

theorem Cut.derivative (c : Cut L U χ q b) {x : V} (hx : x ∈ L) (hp : b<q x) (i j : Idx) :
    D i (c.test j) x = χ x * fieldJet U x i j := by
  have germ : (c.test j).value =ᶠ[𝓝 x] fun y => χ x*U y j := by
    rcases c.outer x hx hp with h|h
    · filter_upwards [h] with y hy
      change χ y*U y j=_
      rw [hy]
    · filter_upwards [h] with y hy
      change χ y*U y j=_
      simp [hy]
  have d := (c.smooth x hx).differentiableAt (by simp)
  have e := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Idx => ℝ) j).hasFDerivAt.comp
    x d.hasFDerivAt).const_mul (χ x)
  change fderiv ℝ (c.test j).value x (basisVec i) = _
  rw [germ.fderiv_eq]
  exact DFunLike.congr_fun e.fderiv _

theorem Cut.source (c : Cut L U χ q b) {x : V} (hx : x ∈ L) (hp : b<q x) (i j : Idx) :
    |rhs c.test j i x| ≤ |χ x| * Source.size U x := by
  have dh := c.derivative hx hp
  unfold rhs
  split
  · have e : div c.test x = χ x * (fieldJet U x).trace := by
      simp only [div,total_val,dh,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]
    rw [e,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold Source.size
    rw [Real.norm_eq_abs]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rename_i no
    rw [sub_val,dh,dh,← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have one (k : Idx) : |current U x k| ≤ Source.size U x :=
      (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (current U x) k).trans
        (le_add_of_nonneg_left (norm_nonneg _)))
    fin_cases i <;> fin_cases j
    · exact (no rfl).elim
    · exact one 2
    · rw [abs_sub_comm]; exact one 1
    · rw [abs_sub_comm]; exact one 2
    · exact (no rfl).elim
    · exact one 0
    · exact one 1
    · rw [abs_sub_comm]; exact one 0
    · exact (no rfl).elim

end QSR.DC
