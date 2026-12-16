import NormHb
import Constraint1Hb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
open QSR.Target QSR.LocalJet Third Series0ax Taylor0av CommonTP
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 70000
variable {E : Type} [_root_.Field E] [CharZero E]

theorem solveB {M U X T H L R f0 f2 m0 m2 N J : E} (s : Scaled M U X T H L f0 f2 m0 m2 N)
    (gf : Constraint1 M H L R f2 m0 m2 N J)
    (hr : R = (X-11)/3+L/2) (hx : X = -7796/583) (hp : slope X H L R f0 f2 m0 m2 = -3842240/339889) :
    M = bM L ∧ U = bU M H L ∧ X = bX L ∧ T = bT L := by
  have h := gf.rowH
  have g := gf.rowG
  have f := gf.rowF
  have n := s.hn
  have ht : T = bT L := by
    unfold slope at hp
    rw [s.hf0,s.hf2,hr,hx] at hp
    unfold bT
    linear_combination (-583/59168) * hp
  have hj : J = 471*L/721 + 362101695761/149225127744 := by
    rw [s.hf2,hr,hx,ht] at h
    unfold bT at h
    linear_combination (1/138432) * h
  refine ⟨?_,?_,hx,ht⟩
  · rw [hr,hx,hj] at f
    unfold bM
    linear_combination (-3/913345994) * f
  · rw [s.hm0,hr,hx,ht,hj] at g
    rw [hx,ht] at n
    unfold bT at g n
    unfold bU
    linear_combination (1/7869100800) * (g - (-65575840) * n)

end QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
