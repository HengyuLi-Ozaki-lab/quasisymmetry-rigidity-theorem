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
theorem h4P2v {F : Type} [Field F] (σ : ℕ → F) (nz : σ 4 ≠ 0) :
    qeval σ u4P2v = σ 4^8 * H42r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) := by
  have eq := (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c0P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c1P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c2P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c3P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c4P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c5P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c6P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c7P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz))))
    (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c8P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c9P2v) (2*σ 2*σ 0) (σ 4) 5 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c10P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c11P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c12P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c13P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c14P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz)
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u4c15P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledLeaf2v (qeval σ u4c16P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz))))))
  exact eq

end PackT
end QSR.Integration.Ord.AxisField.Lower
