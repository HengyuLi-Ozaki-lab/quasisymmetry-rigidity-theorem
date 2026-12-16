import Values2p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem total2p : zeroCheck (Data.plus (Data.plus (Data.plus (Data.plus vP2p0 vP2p1) (Data.plus vP2p2 vP2p3)) (Data.plus (Data.plus vP2p4 vP2p5) (Data.plus vP2p6 (Data.plus vP2p7 vP2p8)))) (runCode rhs2o).neg) = true := by
  decide +kernel

theorem assemble2p
    (h0 : compute2o equations2o plan2o_0 = vP2p0)
    (h1 : compute2o equations2o plan2o_1 = vP2p1)
    (h2 : compute2o equations2o plan2o_2 = vP2p2)
    (h3 : compute2o equations2o plan2o_3 = vP2p3)
    (h4 : compute2o equations2o plan2o_4 = vP2p4)
    (h5 : compute2o equations2o plan2o_5 = vP2p5)
    (h6 : compute2o equations2o plan2o_6 = vP2p6)
    (h7 : compute2o equations2o plan2o_7 = vP2p7)
    (h8 : compute2o equations2o plan2o_8 = vP2p8)
    : inspectPlan2o equations2o total2o rhs2o = true := by
  unfold inspectPlan2o total2o
  simp only [pair2p,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  exact total2p
end QSR.Integration.Ord.AxisField.Lower.PackT
