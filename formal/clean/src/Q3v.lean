import GenericBase2v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 12000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

namespace PackT
theorem h3P2v {F : Type} [Field F] (σ : ℕ → F) (nz : σ 4 ≠ 0) :
    qeval σ u3P2v = σ 4^8 * H32r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) := by
  have eq := (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u3c0P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u3c1P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u3c2P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u3c3P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u3c4P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u3c5P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u3c6P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u3c7P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u3c8P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)))))
  exact eq

end PackT
end QSR.Integration.Ord.AxisField.Lower
