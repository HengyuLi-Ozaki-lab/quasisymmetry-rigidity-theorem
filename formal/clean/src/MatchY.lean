import AxJump
import AxFrame
import RegSolve
import MatchRaw

/-! Dependence of the last cubic equation on the fourth jet.
Only the derivative of the cubic tangential coefficients is sampled
in this step. The pure X binormal of degree three is absent. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

variable (c : Coeff) (r : Remaining) (x : Jet) (z : Pair)

theorem cp_t_fixed : (cp c r z).t = (cp c r 0).t := by
  unfold cp
  rw [raw_zero]
  rfl

theorem cp_Dt_jump (i : Fin 4) :
    formalD z ((cp c r z).t i) x =
    formalD 0 ((cp c r 0).t i) x + fderiv ℝ ((cp c r 0).t i) x (0,z) := by
  rw [cp_t_fixed]
  unfold formalD
  rw [← map_add]
  simp

variable (ht : ∀ i, fderiv ℝ ((cp c r 0).t i) x (0,z) = T c x.1 z i)

include ht in
theorem cp_du (i : Fin 4) :
    (cp c r z).u i x = (cp c r 0).u i x + T c x.1 z i / k x.1 := by
  let sp := spin (cf c r 0) 3 (atY (cp c r 0).t) i.val x
  change ((raw c r z).lng i x + (2*formalD z ((cp c r z).t i) x +
     spin (cf c r z) 3 (atY (cp c r z).t) i.val x)) / (2*k x.1) =
     ((raw c r 0).lng i x + (2*formalD 0 ((cp c r 0).t i) x + sp)) / (2*k x.1) + _
  rw [raw_zero,cp_Dt_jump,ht,cp_t_fixed c r z]
  have e : spin (cf c r z) 3 (atY (cp c r 0).t) i.val x = sp := rfl
  rw [e]
  ring

include ht in
theorem cp_dv (i : Fin 3) :
    (cp c r z).v i x = (cp c r 0).v i x +
      -k x.1^2 * ((3-i.val)*(T c x.1 z i.castSucc/k x.1) -
      j x.1 * ((i.val:ℝ)+1) * (T c x.1 z i.succ/k x.1)) / ((i.val:ℝ)+1) := by
  change -((raw c r z).vol i x + area (cf c r z) (cp c r z).u i x) *
    k x.1 / ((i.val:ℝ)+1) =
    -((raw c r 0).vol i x + area (cf c r 0) (cp c r 0).u i x) *
    k x.1 / ((i.val:ℝ)+1) + _
  have a (w : Pair) : (cf c r w).k x = k x.1 := rfl
  have b (w : Pair) : (cf c r w).S x = j x.1 := rfl
  simp only [area,a,b,raw_zero c r z,cp_du c r x z ht]
  push_cast
  ring

set_option maxHeartbeats 600000 in
theorem cy_change (_ha : c.a ≠ 0) (hk : k x.1 ≠ 0)
    (ht : ∀ i, fderiv ℝ ((cp c r 0).t i) x (0,z) = T c x.1 z i) :
    cy c r z x = cy c r 0 x + dy3 c x.1 z := by
  have a (w : Pair) : (cf c r w).k x = k x.1 := rfl
  have b (w : Pair) : (cf c r w).S x = j x.1 := rfl
  have t (w : Pair) : (cf c r w).τ x = tau c x.1 := rfl
  have ca (w : Pair) : (cf c r w).a = c.a := rfl
  have cb (w : Pair) : (cf c r w).b = c.b := rfl
  have du2 : (cp c r z).u 2 x = (cp c r 0).u 2 x + U2 x.1 z := cp_du c r x z ht 2
  have du3 : (cp c r z).u 3 x = (cp c r 0).u 3 x + U3 x.1 z := cp_du c r x z ht 3
  have dv0 : (cp c r z).v 0 x = (cp c r 0).v 0 x + B0 c x.1 z := by
    rw [cp_dv c r x z ht]
    norm_num [B0,U0,U1,T,Fin.castSucc,Fin.succ]
    exact Or.inl rfl
  have dv1 : (cp c r z).v 1 x = (cp c r 0).v 1 x + B1 c x.1 z := by
    rw [cp_dv c r x z ht]
    norm_num [B1,U1,U2,T,Fin.castSucc,Fin.succ]
    ring!
  have dv2 : (cp c r z).v 2 x = (cp c r 0).v 2 x + B2 x.1 z := by
    rw [cp_dv c r x z ht]
    norm_num [B2,U2,U3,T,Fin.castSucc,Fin.succ]
    ring!
  simp only [cy,endRow,raw_zero c r z,cf_BX c r _ x hk,cf_BY c r _ x hk,
    a,b,t,ca,cb,cp_t_fixed c r z,du2,du3,dv0,dv1,dv2,dy3,dot,dwPos]
  ring

end QSR.Integration.Ord.Lead.Var
