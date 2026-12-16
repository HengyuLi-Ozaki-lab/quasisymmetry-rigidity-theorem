import AxJumpProof
import BasePrincipal
import Universal
noncomputable section
namespace QSR.Integration.Ord.Lead
open scoped ContDiff

namespace Var

variable (c : Coeff) (r : Remaining) (x : Jet) (z : Pair)
variable (ha : c.a ≠ 0) (hk : k x.1 ≠ 0)

theorem row_step :
    (firstModel c r).rowR (bump x z) = (firstModel c r).rowR x + pr c x.1 z := by
  let A := firstModel c r
  change A.p x.1*(x.2.1+z.1)+A.q x.1*(x.2.2+z.2)+A.lowR x.1 =
    A.p x.1*x.2.1+A.q x.1*x.2.2+A.lowR x.1+(A.p x.1*z.1+A.q x.1*z.2)
  ring

include ha hk
theorem W_step (t : ℝ) :
    Wfun c r (bump x (t • z)) = Wfun c r x + t *
      (fderiv ℝ (baseG c) x.1 (0,0,z)+k x.1*d x.1*pr c x.1 z/3 + dg3 c x.1 z) := by
  have inc : lowRate (bump x (t • z)) = lowRate x + t • ((0:Pair),(0:Pair),z) :=
    by simp [lowRate,bump]
  have hs := cg_bump c r x (t • z) (t_jump c r x _ ha hk) (l_jump c r x _ ha hk)
    (v_jump c r x _ ha hk)
  unfold Wfun
  rw [hs,inc,row_step,map_add,map_smul,(homogeneous z c x.1 t).2]
  simp only [smul_eq_mul,show (bump x (t • z)).1 = x.1 from rfl,
    show pr c x.1 (t • z) = t*pr c x.1 z by simp [pr]; ring]
  ring

theorem W_rate (sm : ContDiffAt ℝ 2 (Wfun c r) x) :
    fderiv ℝ (Wfun c r) x (0,z) =
      fderiv ℝ (baseG c) x.1 (0,0,z)+k x.1*d x.1*pr c x.1 z/3 + dg3 c x.1 z := by
  have hz : bump x ((0:ℝ) • z) = x := by simp [bump]
  have v : HasDerivAt (fun t : ℝ => bump x (t • z)) (0,z) 0 :=
    (hasDerivAt_const 0 x.1).prodMk (by simpa using
      (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x.2))
  have df := sm.differentiableAt (by norm_num)
  rw [← hz] at df
  have h := df.hasFDerivAt.comp_hasDerivAt 0 v
  rw [hz] at h
  apply h.unique
  rw [funext (W_step c r x z ha hk) (f := Wfun c r ∘ fun t : ℝ => bump x (t • z))]
  simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const
    (fderiv ℝ (baseG c) x.1 (0,0,z)+k x.1*d x.1*pr c x.1 z/3 + dg3 c x.1 z)).const_add
    (Wfun c r x))

theorem H_affine (sm : ContDiffAt ℝ 2 (Wfun c r) x) :
    Hfun c r x z = target c x.1 z + lowerH c r x := by
  have first : rOne (firstModel c r) x z = pr c x.1 z + rOne (firstModel c r) x 0 := by
    let A := firstModel c r
    change A.p x.1*z.1+A.q x.1*z.2+A.dr x =
      A.p x.1*z.1+A.q x.1*z.2+(A.p x.1*0+A.q x.1*0+A.dr x)
    ring
  unfold lowerH Hfun formalD
  rw [show (lowRate x,z) = (lowRate x,(0:Pair))+((0:Low),z) by simp,map_add,
    W_rate c r x z ha hk sm,first,y_change c r x z ha hk,←principalH c x.1 z ha hk]
  ring
end Var
end QSR.Integration.Ord.Lead
