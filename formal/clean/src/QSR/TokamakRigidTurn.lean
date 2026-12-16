import QSR.TokamakFlowFirstJet
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The actual one-parameter proper rotations driven by the constant angular
axis velocity, including the rigid first jet for this specific motion. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.Rotation QSR.TokamakTaylor Matrix Set Function
open scoped ContDiff Topology

def tokamakTurn (b : V) (t : ℝ) : V →L[ℝ] V := NormedSpace.exp ℝ (t • crossCLM b)

theorem tokamakTurn_smooth (b : V) : ContDiff ℝ ∞ (tokamakTurn b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact ((NormedSpace.exp_analytic (𝕂 := ℝ) (t • crossCLM b)).contDiffAt).comp t
    (contDiffAt_id.smul contDiffAt_const)

@[simp] theorem tokamakTurn_zero (b : V) : tokamakTurn b 0 = 1 := by
  simp [tokamakTurn,NormedSpace.exp_zero]

theorem tokamakTurn_add (b : V) (s t : ℝ) :
    tokamakTurn b (s+t) = tokamakTurn b s * tokamakTurn b t := by
  rw [tokamakTurn,add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl (crossCLM b)).smul_left s |>.smul_right t)

def tokamakTurnEquiv (b : V) (t : ℝ) : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofUnit
    ⟨tokamakTurn b t,tokamakTurn b (-t),by rw [← tokamakTurn_add,add_neg_cancel,tokamakTurn_zero],
      by rw [← tokamakTurn_add,neg_add_cancel,tokamakTurn_zero]⟩

theorem tokamakTurn_path (b x : V) (t : ℝ) :
    HasDerivAt (fun s => tokamakTurn b s x) (b ×₃ tokamakTurn b t x) t := by
  have der := hasDerivAt_exp_smul_const' (crossCLM b) t
  exact (ContinuousLinearMap.apply ℝ V x).hasFDerivAt.comp_hasDerivAt t der

/-- Uniqueness here uses the Euclidean skew symmetry of the infinitesimal
rotation, so the squared separation of the two actual paths is constant. -/
theorem tokamakTurn_of_trajectory {b : V} {P : ℝ → V} {I : Set ℝ}
    (ci : Convex ℝ I) (zi : (0:ℝ) ∈ I)
    (path : ∀ t ∈ I, HasDerivAt P (b ×₃ P t) t) {t : ℝ} (ht : t ∈ I) :
    P t = tokamakTurn b t (P 0) := by
  let d := fun s => P s - tokamakTurn b s (P 0)
  have ds (s : ℝ) (hs : s ∈ I) : HasDerivAt d (b ×₃ d s) s := by
    simpa only [d,map_sub] using (path s hs).sub (tokamakTurn_path b (P 0) s)
  have normD (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun s => d s ⬝ᵥ d s) 0 s := by
    have eqn := dotCLM.hasDerivAt_of_bilinear (ds s hs) (ds s hs)
    convert eqn using 1
    change 0 = d s ⬝ᵥ b ×₃ d s + (b ×₃ d s) ⬝ᵥ d s
    rw [dotProduct_comm (b ×₃ d s),dot_cross_self,add_zero]
  have same := ci.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0:ℝ))
    (fun s hs => (normD s hs).hasDerivWithinAt) (C := 0) (fun _ _ => by simp) zi ht
  have zero : d t ⬝ᵥ d t = 0 := by simpa [d,tokamakTurn_zero] using same
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp zero)

theorem tokamakTurn_rigid (b : V) (t : ℝ) :
    (∀ x y : V, tokamakTurn b t x ⬝ᵥ tokamakTurn b t y = x ⬝ᵥ y) ∧
    (∀ x y : V, tokamakTurn b t (x ×₃ y) = tokamakTurn b t x ×₃ tokamakTurn b t y) ∧
    ∀ x : V, b ×₃ x = 0 → tokamakTurn b t x = x := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    let X := fun s => tokamakTurn b s x
    let Y := fun s => tokamakTurn b s y
    have dz (s : ℝ) : HasDerivAt (fun s => X s ⬝ᵥ Y s) 0 s := by
      convert dotCLM.hasDerivAt_of_bilinear (tokamakTurn_path b x s) (tokamakTurn_path b y s) using 1
      change 0 = X s ⬝ᵥ b ×₃ Y s + (b ×₃ X s) ⬝ᵥ Y s
      rw [dotProduct_comm (b ×₃ X s),triple_product_permutation (Y s) b (X s),
        triple_product_permutation (X s) b (Y s),← cross_anticomm (X s) (Y s),dotProduct_neg]
      abel
    simpa [X,Y] using is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt)
      (fun s => (dz s).deriv) t 0
  · intro x y
    let P := fun s => tokamakTurn b s x ×₃ tokamakTurn b s y
    have hd (s : ℝ) : HasDerivAt P (b ×₃ P s) s := by
      rw [show b ×₃ P s = _ from leibniz_cross b (tokamakTurn b s x) (tokamakTurn b s y)]
      have eqn := crossCLM.hasDerivAt_of_bilinear (tokamakTurn_path b x s) (tokamakTurn_path b y s)
      convert eqn using 1
      apply add_comm
    simpa [P] using (tokamakTurn_of_trajectory convex_univ (mem_univ 0) (fun s _ => hd s) (mem_univ t)).symm
  · intro x hx
    apply Eq.symm
    exact tokamakTurn_of_trajectory (P := fun _ => x) convex_univ (mem_univ 0)
      (fun s _ => hx ▸ hasDerivAt_const s x) (mem_univ t)

/-- The specific smooth rigid motion used to average any of the actual
observation charts. It closes after a common generator return, fixes the
axis normal, and carries every first derivative at the starting mark to the
corresponding derivative at time t. -/
theorem strongQS_circle_flow_turn_data {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {a c : V} {R₂ : ℝ} (an : a ≠ 0) (rp : 0 < R₂)
    (circle : ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
      a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = R₂)
    {I : Set ℝ} {D : Set (ℝ × ℝ)} {F : Cyl → V} {H T : ℝ}
    (patch : GeneratorFlowPatch Ω u I D F) (center : 0 ∈ D)
    (labels : ∀ q ∈ I ×ˢ D, (strength B (F q)-H,alongB B (F q)) = q.2)
    (critical : ∀ t ∈ I, grad ψ (F (t,0)) = 0) (ti : T ∈ I) (loop : F (T,0) = F (0,0)) :
    ∃ l : ℝ, l ≠ 0 ∧ Periodic (tokamakTurn (l • a)) T ∧ ∀ t ∈ I,
      F (t,0)-c = tokamakTurn (l • a) t (F (0,0)-c) ∧
      ∀ v : Cyl, fderiv ℝ F (t,0) v = tokamakTurn (l • a) t (fderiv ℝ F (0,0) v) := by
  obtain ⟨l,ln,rot⟩ := strongQS_circle_axis_generator_rotation ho he hq an rp circle
  let b := l • a
  have path (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s : ℝ => F (s,0)-c) (b ×₃ (F (t,0)-c)) t := by
    have m : (t,(0:ℝ × ℝ)) ∈ I ×ˢ D := ⟨ht,center⟩
    have df := ((patch.regular _ m).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => (s,(0:ℝ × ℝ))) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0:ℝ × ℝ)))
    have ang := rot _ (subset_closure (patch.inside _ m)) (critical t ht)
    change u (F (t,0)) = l • (a ×₃ (F (t,0)-c)) at ang
    simpa only [b,LinearMap.map_smul₂,patch.velocity _ m,ang] using df.sub_const c
  have motion (t : ℝ) (ht : t ∈ I) :=
    tokamakTurn_of_trajectory patch.timeConvex patch.zeroMem path ht
  have normal (t : ℝ) : tokamakTurn b t a = a :=
    (tokamakTurn_rigid b t).2.2 a (by simp [b,LinearMap.map_smul₂])
  have mark (t : ℝ) (ht : t ∈ I) := subset_closure (patch.inside (t,0) ⟨ht,center⟩)
  refine ⟨l,ln,?_,?_⟩
  · let d := F (0,0)-c
    have endFix : tokamakTurn b T d = d := (motion T ti).symm.trans (by rw [loop])
    have rigid := tokamakTurn_rigid b T
    have crossFix : tokamakTurn b T (a ×₃ d) = a ×₃ d := by rw [rigid.2.1,normal,endFix]
    have shape := (circle (F (0,0))).mp ⟨mark 0 patch.zeroMem,critical 0 patch.zeroMem⟩
    have ind : (a ×₃ d) ⬝ᵥ (a ×₃ d) ≠ 0 := by
      rw [cross_dot_cross,show a ⬝ᵥ d = 0 from shape.1,zero_mul,sub_zero,show d ⬝ᵥ d = R₂ from shape.2]
      exact mul_ne_zero (dotProduct_self_eq_zero.not.mpr an) rp.ne'
    have unit : tokamakTurn b T = 1 := by
      ext1 v
      apply sub_eq_zero.mp
      apply QSR.VacuumRank.separates ind
      · rw [dotProduct_sub,← crossFix,rigid.1,crossFix]; simp
      · rw [dotProduct_sub,← normal T,rigid.1,normal]; simp
      · rw [dotProduct_sub,← endFix,rigid.1,endFix]; simp
    intro t
    rw [show tokamakTurn (l • a) (t+T) = _ from tokamakTurn_add b t T,unit,mul_one]
  · intro t ht
    have m := motion t ht
    have rigid := tokamakTurn_rigid b t
    obtain ⟨ub,ugh,ugg⟩ := strongQS_circle_axis_frame_transport ho he hq an rp circle
      (mark 0 patch.zeroMem) (critical 0 patch.zeroMem) (mark t ht) (critical t ht)
      (tokamakTurnEquiv b t) rigid.1 rigid.2.1 (normal t) m.symm
    exact ⟨m,tokamak_chart_derivative_of_frame_transport ho he hq patch labels center ht
      (critical 0 patch.zeroMem) (critical t ht) (tokamakTurnEquiv b t) rigid.1 ub ugh ugg⟩

#print axioms strongQS_circle_flow_turn_data
#print axioms tokamakTurn_path
#print axioms tokamakTurn_smooth
#print axioms tokamakTurn_zero
#print axioms tokamakTurn_add
#print axioms tokamakTurn_of_trajectory
#print axioms tokamakTurn_rigid
end QSR.Target
