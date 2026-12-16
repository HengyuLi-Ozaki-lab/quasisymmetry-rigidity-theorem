import Poly68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Fast Pack
noncomputable def faceP68 : Expr68 :=
  (.add (.add (.add (.add (.add (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))
   (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.atom 0)) (.pow (.atom 1) 2)))
   (.add (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.atom 0)) (.atom 5))
   (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.pow (.atom 1) 4))))
   (.add (.add (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.pow (.atom 1) 2)) (.atom 5))
   (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.pow (.atom 5) 2)))
   (.add (.mul (.mul (.mul (.lit 22) (.atom 2)) (.pow (.atom 0) 2)) (.atom 1))
   (.add (.mul (.mul (.mul (.lit 44) (.atom 2)) (.atom 0)) (.pow (.atom 1) 3))
   (.mul (.mul (.mul (.mul (.lit 92) (.atom 2)) (.atom 0)) (.atom 1)) (.atom 5))))))
   (.add (.add (.add (.mul (.mul (.mul (.lit 24) (.atom 2)) (.atom 0)) (.atom 6))
   (.mul (.mul (.lit 22) (.atom 2)) (.pow (.atom 1) 5)))
   (.add (.mul (.mul (.mul (.lit 92) (.atom 2)) (.pow (.atom 1) 3)) (.atom 5))
   (.add (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 1) 2)) (.atom 6))
   (.mul (.mul (.mul (.lit 70) (.atom 2)) (.atom 1)) (.pow (.atom 5) 2)))))
   (.add (.add (.mul (.mul (.mul (.lit 24) (.atom 2)) (.atom 5)) (.atom 6))
   (.mul (.mul (.lit 8) (.atom 3)) (.pow (.atom 0) 2)))
   (.add (.mul (.mul (.mul (.lit 16) (.atom 3)) (.atom 0)) (.pow (.atom 1) 2))
   (.add (.mul (.mul (.mul (.lit 16) (.atom 3)) (.atom 0)) (.atom 5))
   (.mul (.mul (.lit 8) (.atom 3)) (.pow (.atom 1) 4)))))))
   (.add (.add (.add (.add (.mul (.mul (.mul (.lit 16) (.atom 3)) (.pow (.atom 1) 2)) (.atom 5))
   (.mul (.mul (.lit 8) (.atom 3)) (.pow (.atom 5) 2)))
   (.add (.mul (.lit 4) (.pow (.atom 0) 3))
   (.mul (.mul (.lit 9) (.pow (.atom 0) 2)) (.pow (.atom 1) 2))))
   (.add (.add (.mul (.mul (.lit 11) (.pow (.atom 0) 2)) (.atom 5))
   (.mul (.mul (.lit 6) (.atom 0)) (.pow (.atom 1) 4)))
   (.add (.mul (.mul (.mul (.lit 36) (.atom 0)) (.pow (.atom 1) 2)) (.atom 5))
   (.add (.mul (.mul (.mul (.lit 18) (.atom 0)) (.atom 1)) (.atom 6))
   (.mul (.mul (.lit 18) (.atom 0)) (.pow (.atom 5) 2))))))
   (.add (.add (.add (.mul (.mul (.lit 4) (.atom 0)) (.atom 7))
   (.pow (.atom 1) 6))
   (.add (.mul (.mul (.lit 25) (.pow (.atom 1) 4)) (.atom 5))
   (.add (.mul (.mul (.lit 18) (.pow (.atom 1) 3)) (.atom 6))
   (.mul (.mul (.lit 51) (.pow (.atom 1) 2)) (.pow (.atom 5) 2)))))
   (.add (.add (.mul (.mul (.lit 4) (.pow (.atom 1) 2)) (.atom 7))
   (.mul (.mul (.mul (.lit 34) (.atom 1)) (.atom 5)) (.atom 6)))
   (.add (.mul (.lit 11) (.pow (.atom 5) 3))
   (.add (.mul (.mul (.lit 4) (.atom 5)) (.atom 7))
   (.mul (.lit 4) (.pow (.atom 6) 2))))))))

end QSR.Integration.Ord.AxisField.Lower
