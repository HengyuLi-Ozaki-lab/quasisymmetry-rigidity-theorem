import QSR.TokamakTaylorRows
import QSR.TokamakChartJet

/-! Recover full Fréchet derivatives at each axis mark from the actual
transverse Taylor polynomials along a lifted circle. Only an open tube is
required for smoothness; values of the cylindrical fields outside it are arbitrary. -/
noncomputable section
namespace QSR.TokamakTaylor
open Set Function Filter
open scoped Topology ContDiff

private def NormalZero (f : Cyl → ℝ) : Prop :=
  ∀ i j : ℕ, ∀ φ : ℝ, ((dir ex)^[i] ((dir ey)^[j] f)) (φ, (0, 0)) = 0

section Local
variable {U : Set Cyl} (hu : IsOpen U)
include hu

private theorem smooth_dir {f : Cyl → ℝ} (h : ContDiffOn ℝ ∞ f U) (v : Cyl) :
    ContDiffOn ℝ ∞ (dir v f) U := by
  intro q hq
  exact (((h.contDiffAt (hu.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

theorem smooth_iter {f : Cyl → ℝ} (h : ContDiffOn ℝ ∞ f U) (v : Cyl) (n : ℕ) :
    ContDiffOn ℝ ∞ ((dir v)^[n] f) U := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact smooth_dir hu ih v

private theorem dir_congr {f g : Cyl → ℝ} (h : EqOn f g U) (v : Cyl) :
    EqOn (dir v f) (dir v g) U := by
  intro q hq
  exact congrArg (fun L : Cyl →L[ℝ] ℝ => L v) ((h.eventuallyEq_of_mem (hu.mem_nhds hq)).fderiv_eq)

private theorem dir_comm {f : Cyl → ℝ} (h : ContDiffOn ℝ ∞ f U) (a b : Cyl) :
    EqOn (dir a (dir b f)) (dir b (dir a f)) U := by
  intro q hq
  have hf := h.contDiffAt (hu.mem_nhds hq)
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hdv (v : Cyl) : fderiv ℝ (dir v f) q =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) q) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  change fderiv ℝ (dir b f) q a = fderiv ℝ (dir a f) q b
  rw [hdv, hdv]
  exact (hf.of_le (m := 2) (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).isSymmSndFDerivAt (by simp) a b

theorem iter_dir_congr {f g : Cyl → ℝ} (h : EqOn f g U) (v : Cyl) (n : ℕ) :
    EqOn ((dir v)^[n] f) ((dir v)^[n] g) U := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [iterate_succ_apply']; exact dir_congr hu ih v

theorem iter_dir_comm {f : Cyl → ℝ} (h : ContDiffOn ℝ ∞ f U) (a b : Cyl) (n : ℕ) :
    EqOn ((dir a)^[n] (dir b f)) (dir b ((dir a)^[n] f)) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (dir_congr hu ih a).trans (dir_comm hu (smooth_iter hu h a n) a b)

private theorem normalZero_dir {f : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U) (van : NormalZero f) (v : Cyl) :
    NormalZero (dir v f) := by
  intro i j φ
  let g := (dir ex)^[i] ((dir ey)^[j] f)
  let q : Cyl := (φ,(0,0))
  have hg := smooth_iter hu (smooth_iter hu hf ey j) ex i
  have hgq : ContDiffAt ℝ ∞ g q := hg.contDiffAt (hu.mem_nhds (axis φ))
  have move := (iter_dir_congr hu (iter_dir_comm hu hf ey v j) ex i).trans
    (iter_dir_comm hu (smooth_iter hu hf ey j) ex v i)
  rw [move (axis φ)]
  have hx : dir ex g q = 0 := by simpa only [iterate_succ_apply'] using van (i+1) j φ
  have hy : dir ey g q = 0 := by
    rw [← iter_dir_comm hu (smooth_iter hu hf ey j) ex ey i (axis φ)]
    simpa only [iterate_succ_apply'] using van i (j+1) φ
  have ht : dir et g q = 0 := by
    have h : HasDerivAt (fun s : ℝ => g (s,(0,0))) (dir et g q) φ :=
      (hgq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ => (s,(0,0))) φ
        ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ ((0,0) : ℝ × ℝ)))
    have eqn : (fun s : ℝ => g (s,(0,0))) = fun _ => 0 := funext (van i j)
    rw [eqn] at h
    simpa using h.deriv.symm
  have hv : v = v.1 • et + v.2.1 • ex + v.2.2 • ey := by
    ext <;> simp [et, ex, ey]
  change fderiv ℝ g q v = 0
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
  change _ • dir et g q + _ • dir ex g q + _ • dir ey g q = 0
  simp [ht, hx, hy]

private theorem full_zero {f : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U) (van : NormalZero f) (φ : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ n f (φ,(0,0)) = 0 := by
  induction n generalizing f with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply]
    exact van 0 0 φ
  | succ n ih =>
    ext m
    rw [iteratedFDeriv_succ_apply_right]
    let w := m (Fin.last n)
    have h := ih (smooth_dir hu hf w) (normalZero_dir hu hf axis van w)
    have hd := (hf.contDiffAt (hu.mem_nhds (axis φ))).fderiv_right (m := ∞) (by simp)
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
    have ev := (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDeriv_comp_left hd hn
    exact congrArg (fun L => L (Fin.init m)) (ev.symm.trans h)

/-- The zero transverse Taylor polynomials on an entire lifted axis force all
mixed angular and transverse Fréchet derivatives to vanish at every mark. -/
theorem full_jet_zero_of_transverse_terms {f : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (axis : ∀ φ : ℝ, (φ,(0,0)) ∈ U) (terms : ∀ j, transverseTerm j f = 0)
    (φ : ℝ) (n : ℕ) : iteratedFDeriv ℝ n f (φ,(0,0)) = 0 :=
  full_zero hu hf axis (derivatives_zero_of_terms_zero terms) φ n

end Local
#print axioms smooth_iter
#print axioms iter_dir_congr
#print axioms iter_dir_comm
#print axioms full_jet_zero_of_transverse_terms
end QSR.TokamakTaylor
