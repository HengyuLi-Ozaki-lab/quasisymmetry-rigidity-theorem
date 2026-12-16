import AxArc
import AxTensor
import RegFinal
import RegG
import MatchY
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Projection QSR.Projection.Gauged

variable (c : Coeff) (r : Remaining) (x : Jet) (z : Pair)
variable (ha : c.a ≠ 0) (hk : k x.1 ≠ 0)
include hk
theorem physical : FirstData c x.1 (V0 c r x) (F0 c r x) := by
  obtain ⟨k₁,k₂⟩ := V_linear c r x hk
  refine ⟨rfl,?_,rfl,rfl,?_,rfl,?_,k₁,k₂,?_⟩ <;>
    intro i <;> simp [F0,V0,restrict]

include ha
theorem t_jump (i : Fin 4) :
    (cp c r 0).t i (bump x z) = (cp c r 0).t i x + T c x.1 z i := by
  let f := fun w => radialPart (config c r 0) (V0 c r w) (F0 c r w) i
  change f (bump x z) = f x + T c x.1 z i
  unfold f
  rw [same_F,V_jump c r x z ha hk]
  exact rad_jump c x.1 z r _ _ (physical c r x hk) i

theorem l_jump (i : Fin 3) :
    (raw c r 0).lng i.succ (bump x z) = (raw c r 0).lng i.succ x + L c x.1 z i := by
  let f := fun w => longPart (config c r 0) (V0 c r w) (F0 c r w) i.succ
  change f (bump x z) = f x + L c x.1 z i
  unfold f
  rw [same_F,V_jump c r x z ha hk]
  exact lng_jump c x.1 z r _ _ (physical c r x hk) i

theorem v_jump (i : Fin 3) :
    (raw c r 0).vol i (bump x z) = (raw c r 0).vol i x := by
  let f := fun w => volPart (config c r 0) (V0 c r w) (F0 c r w) i
  change f (bump x z) = f x
  unfold f
  rw [same_F,V_jump c r x z ha hk]
  exact vol_jump c x.1 z r _ _ (physical c r x hk) i

theorem t_rate (i : Fin 4) :
    fderiv ℝ ((cp c r 0).t i) x (0,z) = T c x.1 z i := by
  apply along x z (sm_cp_t ha hk i)
  intro t
  rw [t_jump c r x _ ha hk,(homogeneous z c x.1 t).1]
  rfl

theorem g_rate : fderiv ℝ (cg c r 0) x (0,z) = dg3 c x.1 z := by
  apply along x z (sm_cg ha hk)
  intro t
  rw [cg_bump c r x _ (t_jump c r x _ ha hk) (l_jump c r x _ ha hk) (v_jump c r x _ ha hk),
    (homogeneous z c x.1 t).2]

theorem y_change : cy c r z x = cy c r 0 x + dy3 c x.1 z :=
  cy_change c r x z ha hk (t_rate c r x z ha hk)
end QSR.Integration.Ord.Lead.Var
