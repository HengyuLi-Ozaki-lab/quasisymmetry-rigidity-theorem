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
theorem h5P2v {F : Type} [Field F] (σ : ℕ → F) (nz : σ 4 ≠ 0) :
    qeval σ u5P2v = σ 4^8 * H52r (σ 1*σ 2) (σ 12) (σ 13) (σ 14) (σ 15) (σ 16) (σ 17)
        (2*σ 2) (σ 11) (σ 0) (σ 10) (σ 5) (σ 6) (σ 27) (2*σ 2*σ 0/σ 4) := by
  have eq := (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c0P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c1P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c2P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz)))
    (scaledAdd2v
    (scaledFixed2v (qeval σ u5c3P2v) (σ 4))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c4P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c5P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz))))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c6P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz)
    (scaledAdd2v
    (scaledFixed2v (qeval σ u5c7P2v) (σ 4))
    (scaledLeaf2v (qeval σ u5c8P2v) (2*σ 2*σ 0) (σ 4) 5 (by decide) nz)))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c9P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c10P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c11P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c12P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz)))))
    (scaledAdd2v
    (scaledAdd2v
    (scaledAdd2v
    (scaledFixed2v (qeval σ u5c13P2v) (σ 4))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c14P2v) (2*σ 2*σ 0) (σ 4) 6 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c15P2v) (2*σ 2*σ 0) (σ 4) 5 (by decide) nz)))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c16P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz)
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c17P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c18P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz))))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c19P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz)
    (scaledAdd2v
    (scaledFixed2v (qeval σ u5c20P2v) (σ 4))
    (scaledLeaf2v (qeval σ u5c21P2v) (2*σ 2*σ 0) (σ 4) 5 (by decide) nz)))
    (scaledAdd2v
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c22P2v) (2*σ 2*σ 0) (σ 4) 4 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c23P2v) (2*σ 2*σ 0) (σ 4) 3 (by decide) nz))
    (scaledAdd2v
    (scaledLeaf2v (qeval σ u5c24P2v) (2*σ 2*σ 0) (σ 4) 2 (by decide) nz)
    (scaledLeaf2v (qeval σ u5c25P2v) (2*σ 2*σ 0) (σ 4) 1 (by decide) nz))))))
  exact eq

end PackT
end QSR.Integration.Ord.AxisField.Lower
