import LowTwoGv
import HighTwoGv
import LowSevenGv
import HighSevenGv
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SignGv
set_option maxHeartbeats 1800000

theorem sides {T : ℝ} (tp : 0<T*(T-1))
    {f g : ℝ → Prop} (hf : f T) (hg : g T)
    (left : ∀ t, 0<t → f (-t) → g (-t) → False)
    (right : ∀ t, 0<t → f (1+t) → g (1+t) → False) : False := by
  rcases (mul_pos_iff.mp tp) with h|h
  · obtain ⟨_,ht⟩ := h
    apply right (T-1) ht
    · rwa [show 1+(T-1)=T by ring]
    rwa [show 1+(T-1)=T by ring]
  apply left (-T) (neg_pos.mpr h.1)
  · rwa [neg_neg]
  rwa [neg_neg]

theorem noTwo (T J : ℝ) (tp : 0<T*(T-1)) (jp : 0<1+2*J)
    (fa : a2 T J=0) (fb : b2 T J=0) : False := by
  obtain ⟨aa|bb,rel⟩ := resultantTwo T J tp fa fb
  · exact sides (f:=fun u => lowTwo u=0) (g:=fun u => leftTwo u*(1+2*J)+rightTwo u=0)
      tp aa rel (fun t h => lowTwoNeg t J h jp) (fun t h => lowTwoPos t J h jp)
  exact sides (f:=fun u => highTwo u=0) (g:=fun u => leftTwo u*(1+2*J)+rightTwo u=0)
    tp bb rel (fun t h => highTwoNeg t J h jp) (fun t h => highTwoPos t J h jp)

theorem noSeven (T J : ℝ) (tp : 0<T*(T-1)) (jp : 0<1+2*J)
    (fa : a7 T J=0) (fb : b7 T J=0) : False := by
  obtain ⟨aa|bb,rel⟩ := resultantSeven T J tp fa fb
  · exact sides (f:=fun u => lowSeven u=0) (g:=fun u => leftSeven u*(1+2*J)+rightSeven u=0)
      tp aa rel (fun t h => lowSevenNeg t J h jp) (fun t h => lowSevenPos t J h jp)
  exact sides (f:=fun u => highSeven u=0) (g:=fun u => leftSeven u*(1+2*J)+rightSeven u=0)
    tp bb rel (fun t h => highSevenNeg t J h jp) (fun t h => highSevenPos t J h jp)

end QSR.Integration.Ord.AxisField.Lower.SignGv
