import RowP132
import Sub133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
set_option maxHeartbeats 1900000000
set_option maxRecDepth 230000

noncomputable def fullP133 : Form65 :=
  (.add (.mul (.atom 1) (.mul (.atom 13) (.add (.mul (.atom 9) (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 1) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.add (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 9) (.add (.mul (.atom 1) (.mul (.atom 13) (.add (.mul (.atom 10) (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.add (.mul (.atom 4) (.add (.mul (.atom 9) (.mul (.atom 4) (.lit (-1)))) (.mul (.atom 3) (.lit (2))))) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (3)))) (.add (.mul (.atom 6) (.lit (-8))) (.lit (12)))))) (.add (.mul (.atom 11) (.mul (.atom 7) (.lit (6)))) (.mul (.atom 3) (.mul (.atom 8) (.lit (4))))))) (.add (.mul (.atom 9) (.mul (.atom 2) (.mul (.atom 7) (.lit (-6))))) (.mul (.atom 11) (.mul (.atom 4) (.mul (.atom 4) (.lit (-1)))))))) (.add (.mul (.atom 9) (.mul (.atom 2) (.lit (8)))) (.mul (.atom 4) (.lit (-4))))))) (.add (.mul (.atom 9) (.add (.mul (.atom 2) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (-8))) (.lit (8))))) (.mul (.atom 3) (.mul (.atom 8) (.lit (4)))))) (.add (.mul (.atom 4) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (-2)))) (.lit (12)))) (.mul (.atom 5) (.lit (-4))))))) (.add (.mul (.atom 3) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (2)))) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (4))) (.lit (-16)))))) (.mul (.atom 1) (.mul (.atom 13) (.mul (.atom 10) (.mul (.atom 11) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (1)))) (.lit (6)))))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 11) (.add (.mul (.atom 3) (.mul (.atom 4) (.lit (2)))) (.add (.mul (.atom 6) (.lit (-8))) (.lit (8))))) (.mul (.atom 3) (.mul (.atom 7) (.lit (-12)))))) (.mul (.atom 3) (.mul (.atom 3) (.mul (.atom 8) (.lit (-8)))))))) (.add (.mul (.atom 0) (.add (.mul (.atom 4) (.add (.mul (.atom 9) (.mul (.atom 4) (.lit (1)))) (.mul (.atom 3) (.lit (-2))))) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (-3)))) (.add (.mul (.atom 12) (.lit (1))) (.add (.mul (.atom 6) (.lit (8))) (.lit (-12))))))) (.mul (.atom 9) (.mul (.atom 7) (.lit (-6))))))) (.add (.mul (.atom 11) (.add (.mul (.atom 0) (.mul (.atom 7) (.lit (-6)))) (.add (.mul (.atom 10) (.mul (.atom 11) (.mul (.atom 3) (.mul (.atom 8) (.lit (4)))))) (.mul (.atom 4) (.mul (.atom 4) (.lit (-1))))))) (.mul (.atom 0) (.mul (.atom 3) (.mul (.atom 8) (.lit (-4)))))))) (.add (.mul (.atom 12) (.add (.mul (.atom 10) (.mul (.atom 2) (.add (.mul (.atom 1) (.mul (.atom 13) (.lit (-1)))) (.lit (1))))) (.mul (.atom 11) (.lit (1))))) (.add (.mul (.atom 13) (.add (.mul (.atom 1) (.mul (.atom 11) (.lit (1)))) (.mul (.atom 10) (.mul (.atom 2) (.lit (-1)))))) (.mul (.atom 11) (.lit (6))))))) (.add (.mul (.atom 0) (.mul (.atom 9) (.mul (.atom 2) (.lit (-1))))) (.mul (.atom 11) (.lit (1)))))))) (.add (.mul (.atom 1) (.mul (.atom 12) (.lit (-1)))) (.lit (-1)))))) (.add (.mul (.atom 12) (.lit (2))) (.add (.mul (.atom 14) (.lit (1))) (.add (.mul (.atom 15) (.lit (1))) (.lit (1))))))

noncomputable def scaleP133 : Form65 := multiplier133 2 3 0 3 false

theorem compareP133 :
    exact133 (comp133 jetP132 scaleP133 fullP133) = true := by decide +kernel

theorem tailP133 :
    test131 (.add fullP133 (.mul (.lit (-1)) rowP131)) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
