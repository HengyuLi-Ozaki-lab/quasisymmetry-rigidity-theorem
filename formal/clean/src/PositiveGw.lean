import QuarticGw
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 200000000
set_option maxRecDepth 160000

noncomputable def qa (x : ℝ) := (x + 1)*(2*x + 1)^2*(4*x + 1)^5

noncomputable def qb (x : ℝ) := 4*x*(2*x + 1)*(4*x + 1)^3*(32*x^3 + 52*x^2 + 21*x + 2)

noncomputable def qc (x : ℝ) := 16*x^2*(4*x + 1)^2*(512*x^6 + 1664*x^5 + 2176*x^4 + 1458*x^3 + 500*x^2 + 73*x + 2)

noncomputable def qd (x : ℝ) := 256*x^3*(2*x + 1)*(4*x + 1)*(128*x^5 + 304*x^4 + 240*x^3 + 79*x^2 + 15*x + 2)

noncomputable def qe (x : ℝ) := 1024*x^4*(2*x + 1)*(512*x^7 + 1920*x^6 + 2976*x^5 + 2508*x^4 + 1261*x^3 + 380*x^2 + 62*x + 4)

theorem no_ordinary (x L : ℝ) (hx : 0<x)
    (root : qa x*L^4+qb x*L^3+qc x*L^2+qd x*L+qe x=0) : False := by
  apply no_quartic _ _ _ _ _ _ _ _ _ root
  · unfold qa
    positivity
  · have value : 8*qa x*qc x-3*qb x^2 =
      16*x^2*(2*x + 1)^2*(4*x + 1)^6*(16384*x^8 + 73728*x^7 + 137216*x^6 + 137024*x^5 + 79584*x^4 + 27064*x^3 + 5037*x^2 + 412*x + 4) := by
        unfold qa qb qc
        ring
    rw [value]
    positivity
  · have value : discriminant (qa x) (qb x) (qc x) (qd x) (qe x) =
      7247757312*x^12*(x + 1)^3*(2*x + 1)^3*(4*x + 1)^12*(8*x + 3)^2*(8*x^2 + 9*x + 2)^4*(209715200*x^16 + 1692401664*x^15 + 6231818240*x^14 + 13919387648*x^13 + 21156413440*x^12 + 23266796544*x^11 + 19203346944*x^10 + 12157409216*x^9 + 5971632416*x^8 + 2283767000*x^7 + 678163704*x^6 + 155019844*x^5 + 26787478*x^4 + 3364605*x^3 + 281915*x^2 + 13020*x + 196) := by
        unfold discriminant invariantI invariantJ qa qb qc qd qe
        ring
    rw [value]
    positivity

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
