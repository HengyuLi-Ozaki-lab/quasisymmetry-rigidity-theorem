import ValuesW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 48000000
set_option maxRecDepth 200000

theorem totalW : zeroCheck (Data.plus (Data.plus (Data.plus (Data.plus mW0 mW1) (Data.plus mW2 (Data.plus mW3 mW4))) (Data.plus (Data.plus mW5 mW6) (Data.plus mW7 (Data.plus mW8 mW9)))) (runCode rhsT1).neg) = true := by
  decide +kernel

theorem assembleW
    (h0 : compute equationsT1 planT1_0 = mW0)
    (h1 : compute equationsT1 planT1_1 = mW1)
    (h2 : compute equationsT1 planT1_2 = mW2)
    (h3 : compute equationsT1 planT1_3 = mW3)
    (h4 : compute equationsT1 planT1_4 = mW4)
    (h5 : compute equationsT1 planT1_5 = mW5)
    (h6 : compute equationsT1 planT1_6 = mW6)
    (h7 : compute equationsT1 planT1_7 = mW7)
    (h8 : compute equationsT1 planT1_8 = mW8)
    (h9 : compute equationsT1 planT1_9 = mW9)
    : inspectPlan equationsT1 totalT1 rhsT1 = true := by
  unfold inspectPlan totalT1
  simp only [pairW,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  exact totalW
end QSR.Integration.Ord.AxisField.Lower.PackT
