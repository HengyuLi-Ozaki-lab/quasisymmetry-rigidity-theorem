import AxDir
import BaseVertical
import MatchPull

noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Projection QSR.Projection.Gauged
open scoped ContDiff
set_option maxHeartbeats 800000
variable (c : Coeff) (r : Remaining) (x : Jet) (z : Pair)
def F0 := restrict 3 (symbolicP c r 0 x)
def V0 := restrict 3 (arc (config c r 0) (symbolicP c r 0) x)

theorem same_F : F0 c r (bump x z) = F0 c r x := by
  unfold F0 symbolicP
  rw [pos_free c r 0 (bump x z),pos_free c r 0 x]
  rfl

variable (ha : c.a ≠ 0) (hk : k x.1 ≠ 0)
include hk
theorem V_linear :
    V0 c r x 1 0 = (-1,U₀ c x.1,V₀ c x.1) ∧ V0 c r x 1 1 = (0,W₀ c x.1,d x.1) := by
  obtain ⟨a,b,q⟩ := frame_rate 0 x hk
  have zero : formalD 0 (fun _ => 0) x = 0 := formal_zero 0 x
  simp only [one_div] at a
  norm_num [V0,restrict,arc,symbolicP,pos,config,zero,a,b,q,U₀,V₀,W₀,hk]
  ring_nf
  trivial

include ha

theorem V_jump : V0 c r (bump x z) = V0 c r x + jump c x.1 z := by
  have dt0 : fderiv ℝ (t₀ c) x.1 (0,0,z) = 0 :=
    primitive x.1 z (sm_t₀ hk) (fun t => by simp only [up_t₀,mul_zero,add_zero])
  have dt1 : fderiv ℝ (t₁ c) x.1 (0,0,z) = 0 :=
    primitive x.1 z (sm_t₁ hk) (fun t => by simp only [up_t₁,mul_zero,add_zero])
  have dt2 : fderiv ℝ (t₂ c) x.1 (0,0,z) = 0 :=
    primitive x.1 z sm_t₂ (fun t => by simp only [up_t₂,mul_zero,add_zero])
  funext n i
  match n,i with
  | 1,0 => rw [Pi.add_apply,Pi.add_apply,(V_linear c r (bump x z) hk).1,(V_linear c r x hk).1,
      show jump c x.1 z 1 0 = 0 from rfl,add_zero]; rfl
  | 1,1 => rw [Pi.add_apply,Pi.add_apply,(V_linear c r (bump x z) hk).2,(V_linear c r x hk).2,
      show jump c x.1 z 1 1 = 0 from rfl,add_zero]; rfl
  | 2,0 | 2,1 | 2,2 =>
    norm_num [V0,restrict,arc,symbolicP,pos,config,posVec,quadratic,atY,vCoeff,pos_t,pos_u,pos_v,
      show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,jump]
    all_goals simp only [low_add x z (sm_t₀ (c:=c) hk),low_add x z (sm_t₁ (c:=c) hk),
      low_add x z (sm_t₂ (c:=c)),low_add x z (sm_u₀ (c:=c) hk),low_add x z (sm_u₁ (c:=c) hk),
      low_add x z (sm_u₂ (c:=c) hk),low_add x z (sm_v₀ (c:=c) hk),low_add x z (sm_v₁ (c:=c) hk),
      low_add x z (sm_middle ha hk),dt0,dt1,dt2,du0 c x.1 z hk,du1 c x.1 z hk,du2 c x.1 z hk,
      dv0 c x.1 z hk,dv1 c x.1 z hk,dvh c x.1 z ha hk,show (bump x z).1 = x.1 from rfl]
    all_goals simp; ring_nf; trivial
  | 0,_ | 1,_+2 | 2,_+3 | _+3,_ =>
    simp [V0,restrict,jump,arc]

end QSR.Integration.Ord.Lead.Var
