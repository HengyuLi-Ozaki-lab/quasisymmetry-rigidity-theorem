import AxFrame
import AxJump
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable (x : Jet) (z : Pair)
theorem liftDiff {F : Low → ℝ} (sm : ContDiffAt ℝ ∞ F x.1) :
    formalD 0 (fun w => F w.1) x = fderiv ℝ F x.1 (lowRate x) := by
  have h := (sm.differentiableAt (by simp)).hasFDerivAt.comp x hasFDerivAt_fst
  unfold formalD
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  rfl

theorem low_add {F : Low → ℝ} (sm : ContDiffAt ℝ ∞ F x.1) :
    formalD 0 (fun w => F w.1) (bump x z) =
      formalD 0 (fun w => F w.1) x + fderiv ℝ F x.1 (0,0,z) := by
  rw [liftDiff x sm,liftDiff (bump x z) (F:=F) sm,
    show lowRate (bump x z) = lowRate x + (0,0,z) by simp [lowRate,bump],map_add]
  rfl

theorem along {F : Jet → ℝ} {w : ℝ} (sm : ContDiffAt ℝ ∞ F x)
    (eq : ∀ t : ℝ, F (bump x (t • z)) = F x + t*w) :
    fderiv ℝ F x (0,z) = w := by
  have hz : bump x ((0:ℝ) • z) = x := by simp [bump]
  have v : HasDerivAt (fun t : ℝ => bump x (t • z)) (0,z) 0 :=
    (hasDerivAt_const 0 x.1).prodMk (by simpa using
      (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x.2))
  have df := sm.differentiableAt (by simp)
  rw [← hz] at df
  have h := df.hasFDerivAt.comp_hasDerivAt 0 v
  rw [hz] at h
  apply h.unique
  rw [show F ∘ (fun t : ℝ => bump x (t • z)) = (fun t => F x + t*w) from funext eq]
  simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const w).const_add (F x))

variable (c : Coeff) (y : Low)
theorem homogeneous (t : ℝ) :
    T c y (t • z) = t • T c y z ∧ dg3 c y (t • z) = t * dg3 c y z := by
  have a : u0 y (t • z) = t * u0 y z := by simp [u0]; ring
  have b : u1 y (t • z) = t * u1 y z := by simp [u1]; ring
  have h : u2 (t • z) = t * u2 z := by simp [u2]; ring
  have v : v0 y (t • z) = t * v0 y z := by rw [v0,v0,a,b]; ring
  have w : v1 y (t • z) = t * v1 y z := by rw [v1,v1,b,h]; ring
  have r : pr c y (t • z) = t * pr c y z := by simp [pr]; ring
  have l : vh c y (t • z) = t * vh c y z := by rw [vh,vh,r,b,v]; ring
  have q0 : T0 c y (t • z) = t * T0 c y z := by rw [T0,T0,a,l]; ring
  have q1 : T1 c y (t • z) = t * T1 c y z := by rw [T1,T1,b,v,l]; ring
  have q2 : T2 y (t • z) = t * T2 y z := by rw [T2,T2,h,v,w]; ring
  have q3 : T3 y (t • z) = t * T3 y z := by rw [T3,T3,w]; ring
  constructor
  · funext i
    fin_cases i <;> simp [T,q0,q1,q2,q3]
  · have h1 : L1 c y (t • z) = t * L1 c y z := by unfold L1 lng; rw [a,b,v,l]; ring
    have h2 : L2 c y (t • z) = t * L2 c y z := by unfold L2 lng; rw [b,h,w,v]; ring
    have h3 : L3 c y (t • z) = t * L3 c y z := by unfold L3 lng; rw [h,w]; ring
    simp only [dg3,dwCoeff,cov,q0,q1,q2,q3,h1,h2,h3]
    ring
end QSR.Integration.Ord.Lead.Var
