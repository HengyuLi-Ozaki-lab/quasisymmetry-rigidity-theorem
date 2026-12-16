import Q3v
import Q4v
import Q5v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

namespace PackT
theorem genericP2v {F : Type} [Field F] (σ : ℕ → F) (nz : σ 4 ≠ 0) :
    qeval σ P2v = σ 4^8 * (σ 3^3 * H32r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) +
      σ 3^4 * H42r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) +
      σ 3^5 * H52r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4)) := by
  have eq := scaledAdd2v (scaledAdd2v (scaledOuter2v (σ 3) 3 (h3P2v σ nz))
    (scaledOuter2v (σ 3) 4 (h4P2v σ nz))) (scaledOuter2v (σ 3) 5 (h5P2v σ nz))
  exact eq

theorem hp2v (σ : ℕ → K) (nz : σ 4 ≠ 0) :
    pval σ P2v = σ 4^8 * (σ 3^3 * H32r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) +
      σ 3^4 * H42r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) +
      σ 3^5 * H52r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4)) := by
  rw [←same2v]
  exact genericP2v σ nz

end PackT

end QSR.Integration.Ord.AxisField.Lower
