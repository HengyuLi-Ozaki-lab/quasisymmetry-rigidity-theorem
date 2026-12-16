import NormHb
import Constraint0Hb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
open QSR.Target QSR.LocalJet Third Series0ax Taylor0av CommonTP
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 70000
variable {E : Type} [_root_.Field E] [CharZero E]

theorem solveA {M U X T H L R f0 f2 m0 m2 N J : E} (s : Scaled M U X T H L f0 f2 m0 m2 N)
    (gf : Constraint0 M H L R f2 m0 m2 N J)
    (hr : R = (X-11)/3+L/2) (hx : X = 52/9) (hp : slope X H L R f0 f2 m0 m2 = -320/27) :
    M = aM L ∧ U = aU M H L ∧ X = aX L ∧ T = aT L := by
  have h := gf.rowH
  have g := gf.rowG
  have f := gf.rowF
  have n := s.hn
  have ht : T = aT L := by
    unfold slope at hp
    rw [s.hf0,s.hf2,hr,hx] at hp
    unfold aT
    linear_combination (-9/224) * hp
  have hj : J = 67/1344 := by
    rw [s.hf2,hr,hx,ht] at h
    unfold aT at h
    linear_combination (1/448) * h
  refine ⟨?_,?_,hx,ht⟩
  · rw [hr,hx,hj] at f
    unfold aM
    linear_combination (-1/1782) * f
  · rw [s.hm0,hr,hx,ht,hj] at g
    rw [hx,ht] at n
    unfold aT at g n
    unfold aU
    linear_combination (-1/34560) * (g - (288) * n)

end QSR.Integration.Ord.AxisField.Lower.Labels0au.NormalizeHb
