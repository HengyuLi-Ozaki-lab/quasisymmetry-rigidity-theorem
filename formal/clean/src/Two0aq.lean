import FinalGv
import DefsGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open SignGv
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000

noncomputable def bSolTwo (T J : ℝ) := -4*J*T/3 + 2*J/3 + 8*T/3 - 4/7

noncomputable def lSolTwo (T J : ℝ) := 13*J*T/3 - 13*J/6 + 28*T/3 - 24/7

theorem reduceTwo0 (T J Kc : ℝ)
    (hx : ex0 (2/3) (bSolTwo T J) (-2) (lSolTwo T J) (-9) T J Kc=0)
    (hy : ex2 (2/3) (bSolTwo T J) (-2) (lSolTwo T J) (-9) T J Kc=0) : a2 T J=0 := by
  unfold ex0 bSolTwo lSolTwo at hx
  unfold ex2 bSolTwo lSolTwo at hy
  unfold a2
  linear_combination (49/486)*hx - (-49*J*T/243)*hy

theorem reduceTwo1 (T J Kc : ℝ)
    (hx : ex1 (2/3) (bSolTwo T J) (-2) (lSolTwo T J) (-9) T J Kc=0)
    (hy : ex2 (2/3) (bSolTwo T J) (-2) (lSolTwo T J) (-9) T J Kc=0) : b2 T J=0 := by
  unfold ex1 bSolTwo lSolTwo at hx
  unfold ex2 bSolTwo lSolTwo at hy
  unfold b2
  linear_combination (49/972)*hx - (49*T/486)*hy

theorem closeTwo (B L T J Kc Uc Vc : ℝ) (tp : 0<T*(T-1)) (jp : 0<1+2*J)
    (u : Uc= -(91*B+28*L-356)/504) (v : Vc= -(35*B+28*L-76)/112)
    (bp : (-9)*((1-2*T)*J-T) =
      -2*(2*Uc/(2/3-2)-L-4*(2/3)*(-1)/(2/3-2)^2-2*Vc)/(1-2/3))
    (et : 2/3*(3/2-T)=(2/3)/2+(2/3-2)*Uc/(2*(-1)))
    (f : ex0 (2/3) B (-2) L (-9) T J Kc=0)
    (g : ex1 (2/3) B (-2) L (-9) T J Kc=0)
    (j : ex2 (2/3) B (-2) L (-9) T J Kc=0) : False := by
  have hB : B=bSolTwo T J := by
    unfold bSolTwo
    linear_combination (4)*u + (8/9)*v + (2/27)*bp + (5)*et
  have hL : L=lSolTwo T J := by
    unfold lSolTwo
    linear_combination (5)*u + (-26/9)*v + (-13/54)*bp + (43/4)*et
  rw [hB,hL] at f g j
  exact noTwo T J tp jp (reduceTwo0 T J Kc f j) (reduceTwo1 T J Kc g j)

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
