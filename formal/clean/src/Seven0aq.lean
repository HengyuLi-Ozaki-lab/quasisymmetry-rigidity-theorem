import FinalGv
import DefsGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open SignGv
set_option maxHeartbeats 180000000
set_option maxRecDepth 165000

noncomputable def bSolSeven (T J : ℝ) := -9*J*T/400 + 9*J/800 - T - 1721/2624

noncomputable def lSolSeven (T J : ℝ) := -25051*J*T/160000 + 25051*J/320000 + 23*T/1920 + 2264821/9446400

theorem reduceSeven0 (T J Kc : ℝ)
    (hx : ex0 (7/16) (bSolSeven T J) (59/64) (lSolSeven T J) (128/625) T J Kc=0)
    (hy : ex2 (7/16) (bSolSeven T J) (59/64) (lSolSeven T J) (128/625) T J Kc=0) : a7 T J=0 := by
  unfold ex0 bSolSeven lSolSeven at hx
  unfold ex2 bSolSeven lSolSeven at hy
  unfold a7
  linear_combination (8115828037261962890625/32)*hx - (-8115828037261962890625*J*T/16)*hy

theorem reduceSeven1 (T J Kc : ℝ)
    (hx : ex1 (7/16) (bSolSeven T J) (59/64) (lSolSeven T J) (128/625) T J Kc=0)
    (hy : ex2 (7/16) (bSolSeven T J) (59/64) (lSolSeven T J) (128/625) T J Kc=0) : b7 T J=0 := by
  unfold ex1 bSolSeven lSolSeven at hx
  unfold ex2 bSolSeven lSolSeven at hy
  unfold b7
  linear_combination (8115828037261962890625/16)*hx - (8115828037261962890625*T/8)*hy

theorem closeSeven (B L T J Kc Uc Vc : ℝ) (tp : 0<T*(T-1)) (jp : 0<1+2*J)
    (u : Uc= -(1027091*B-147600*L+1737884)/58791950) (v : Vc= (2606288*B-8141575*L-3386464)/58791950)
    (bp : (128/625)*((1-2*T)*J-T) =
      -2*(2*Uc/(7/16-2)-L-4*(7/16)*(1/32)/(7/16-2)^2-2*Vc)/(1-7/16))
    (et : 7/16*(3/2-T)=(7/16)/2+(7/16-2)*Uc/(2*(1/32)))
    (f : ex0 (7/16) B (59/64) L (128/625) T J Kc=0)
    (g : ex1 (7/16) B (59/64) L (128/625) T J Kc=0)
    (j : ex2 (7/16) B (59/64) L (128/625) T J Kc=0) : False := by
  have hB : B=bSolSeven T J := by
    unfold bSolSeven
    linear_combination (225/4)*u + (-25/64)*v + (-225/4096)*bp + (-113/50)*et
  have hL : L=lSolSeven T J := by
    unfold lSolSeven
    linear_combination (-3973/576)*u + (-25051/9216)*v + (-25051/65536)*bp + (12379/60000)*et
  rw [hB,hL] at f g j
  exact noSeven T J tp jp (reduceSeven0 T J Kc f j) (reduceSeven1 T J Kc g j)

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
