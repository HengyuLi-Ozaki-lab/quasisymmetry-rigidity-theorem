import Cost22

/-! Combining the first order divergence gain with the actual slope
estimate. A bounded truncation error costs one additive t in g. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Source

def budget (C a b d : ℝ) := C+1+2*a+2*b*(d+1)

theorem budget_one {C a b d : ℝ} (hC : 1 ≤ C) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hd : 1 ≤ d) : 1 ≤ budget C a b d := by
  unfold budget
  nlinarith [mul_nonneg (by linarith : 0 ≤ b) (by linarith : 0 ≤ d)]

theorem source_of_gain {C a b d t x y s g m n f : ℝ}
    (hC : 1 ≤ C) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (cx : t*x ≤ C*(s+1)) (cg : g ≤ t*C*(s+1))
    (split : y ≤ 2*m+2*n) (amp : m ≤ a*x)
    (gain : t^2*n ≤ b*(t+f)) (force : f ≤ d*(x+g+1)) :
    SourceBounds (budget C a b d) t x y s := by
  let k := budget C a b d
  have kC : C+1 ≤ k := by unfold k budget; nlinarith
  have ka : 2*a ≤ k := by unfold k budget; nlinarith
  have kb : 2*b*(d+1) ≤ k := by unfold k budget; linarith
  refine ⟨cx.trans (mul_le_mul_of_nonneg_right (le_trans (by linarith) kC)
    (by linarith)),.inr ⟨g+t,2*n,?_,?_,?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kC ht)
      (by linarith : 0 ≤ s+1))
    linarith only [cg,mul_nonneg ht hs]
  · linarith only [split,amp,mul_le_mul_of_nonneg_right ka hx]
  · have big : t+f ≤ (d+1)*(x+(g+t)+1) := by
      nlinarith only [force,mul_nonneg (show 0 ≤ d by linarith) ht,hx,hg]
    have le := mul_le_mul_of_nonneg_right kb (show 0 ≤ x+(g+t)+1 by linarith)
    linarith only [gain,mul_le_mul_of_nonneg_left big (show 0 ≤ b by linarith),le]

end QSR.DC.Rate
