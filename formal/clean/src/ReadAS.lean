import RowsAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000
theorem oldSlot9 (σ : ℕ → K) :
    (substJet 9).eval σ=2*(σ 9)*(σ 2)*(σ 0)*(σ 14) := by
  rw [show substJet 9 = (.mul (.mul (.lit (2)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 9) (.atom 14)))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot10 (σ : ℕ → K) :
    (substJet 10).eval σ=(σ 10) - 2 := by
  rw [show substJet 10 = (.add (.mul (.lit (1)) (.atom 10))
    (.lit (-2))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot11 (σ : ℕ → K) :
    (substJet 11).eval σ=2*(σ 10)^2 - 6*(σ 10) + (σ 11) + 8 := by
  rw [show substJet 11 = (.add (.add (.mul (.lit (2)) (powHW1j (.atom 10) 2))
    (.mul (.lit (-6)) (.atom 10)))
    (.add (.mul (.lit (1)) (.atom 11))
    (.lit (8)))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot12 (σ : ℕ → K) :
    (substJet 12).eval σ=(σ 15) + 6*(σ 10)^3 - 22*(σ 10)^2 + 7*(σ 10)*(σ 11) + 48*(σ 10) - 12*(σ 11) - 48 := by
  rw [show substJet 12 = (.add (.add (.mul (.lit (6)) (powHW1j (.atom 10) 3))
    (.add (.mul (.lit (-22)) (powHW1j (.atom 10) 2))
    (.mul (.lit (7)) (.mul (.atom 10) (.atom 11)))))
    (.add (.add (.mul (.lit (48)) (.atom 10))
    (.mul (.lit (-12)) (.atom 11)))
    (.add (.mul (.lit (1)) (.atom 15))
    (.lit (-48))))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot13 (σ : ℕ → K) :
    (substJet 13).eval σ=4*(σ 13) := by
  rw [show substJet 13 = (.mul (.lit (4)) (.atom 13)) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot15 (σ : ℕ → K) :
    (substJet 15).eval σ=1 := by
  rw [show substJet 15 = (.lit (1)) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot16 (σ : ℕ → K) :
    (substJet 16).eval σ=-(σ 12) + 2*(σ 2)*(σ 0)*(σ 14)*(σ 13) - (σ 10) + 2 := by
  rw [show substJet 16 = (.add (.add (.mul (.mul (.lit (2)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (-1)) (.atom 10)))
    (.add (.mul (.lit (-1)) (.atom 12))
    (.lit (2)))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot17 (σ : ℕ → K) :
    (substJet 17).eval σ=-(σ 16) + (σ 12)^2 - 2*(σ 12)*(σ 2)*(σ 0)*(σ 14)*(σ 13) + (σ 12)*(σ 10) - 2*(σ 12) - 2*(σ 2)*(σ 0)*(σ 14)*(σ 13)*(σ 10) + 8*(σ 2)*(σ 0)*(σ 14)*(σ 13) - 2*(σ 10) - (σ 11) := by
  rw [show substJet 17 = (.add (.add (.add (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 10) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 12) (.mul (.atom 13) (.atom 14)))))
    (.add (.mul (.mul (.lit (8)) (.atom 0)) (.mul (.atom 2) (.mul (.atom 13) (.atom 14))))
    (.mul (.lit (1)) (.mul (.atom 10) (.atom 12)))))
    (.add (.add (.mul (.lit (-2)) (.atom 10))
    (.mul (.lit (-1)) (.atom 11)))
    (.add (.mul (.lit (1)) (powHW1j (.atom 12) 2))
    (.add (.mul (.lit (-2)) (.atom 12))
    (.mul (.lit (-1)) (.atom 16)))))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem oldSlot18 (σ : ℕ → K) :
    (substJet 18).eval σ=-(σ 17) + 3*(σ 16)*(σ 12) - 4*(σ 16)*(σ 2)*(σ 0)*(σ 14)*(σ 13) - (σ 15) - (σ 12)^3 + 2*(σ 12)^2*(σ 2)*(σ 0)*(σ 14)*(σ 13) - 4*(σ 12)*(σ 2)*(σ 0)*(σ 14)*(σ 13) + (σ 12)*(σ 10)^2 + 2*(σ 12)*(σ 11) + 4*(σ 12) - 2*(σ 2)*(σ 0)*(σ 14)*(σ 13)*(σ 10)^2 - 4*(σ 2)*(σ 0)*(σ 14)*(σ 13)*(σ 11) - 2*(σ 10)^2 - (σ 10)*(σ 11) := by
  rw [show substJet 18 = (.add (.add (.add (.mul (.mul (.lit (-2)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 10) 2) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 11) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (2)) (.mul (.atom 0) (.atom 2))) (.mul (powHW1j (.atom 12) 2) (.mul (.atom 13) (.atom 14))))))
    (.add (.add (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 12) (.mul (.atom 13) (.atom 14))))
    (.mul (.mul (.lit (-4)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 13) (.mul (.atom 14) (.atom 16)))))
    (.add (.mul (.lit (1)) (.mul (powHW1j (.atom 10) 2) (.atom 12)))
    (.mul (.lit (-2)) (powHW1j (.atom 10) 2)))))
    (.add (.add (.mul (.lit (-1)) (.mul (.atom 10) (.atom 11)))
    (.add (.mul (.lit (2)) (.mul (.atom 11) (.atom 12)))
    (.mul (.lit (-1)) (powHW1j (.atom 12) 3))))
    (.add (.add (.mul (.lit (3)) (.mul (.atom 12) (.atom 16)))
    (.mul (.lit (4)) (.atom 12)))
    (.add (.mul (.lit (-1)) (.atom 15))
    (.mul (.lit (-1)) (.atom 17)))))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot1 (σ : ℕ → K) :
    (velocity 1).eval σ=8*(σ 9)*(σ 2)*(σ 0)*(σ 14)*(σ 13)*(σ 19) := by
  rw [show velocity 1 = (.mul (.mul (.lit (8)) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 9) (.atom 13)) (.mul (.atom 14) (.atom 19)))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot9 (σ : ℕ → K) :
    (velocity 9).eval σ=-(σ 12)*(σ 9) + 2*(σ 9)*(σ 2)*(σ 0)*(σ 14)*(σ 13) - (σ 9)*(σ 10) := by
  rw [show velocity 9 = (.add (.mul (.mul (.lit (2)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 9) (.mul (.atom 13) (.atom 14))))
    (.add (.mul (.lit (-1)) (.mul (.atom 9) (.atom 10)))
    (.mul (.lit (-1)) (.mul (.atom 9) (.atom 12))))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot10 (σ : ℕ → K) :
    (velocity 10).eval σ=2*(σ 10) + (σ 11) := by
  rw [show velocity 10 = (.add (.mul (.lit (2)) (.atom 10))
    (.mul (.lit (1)) (.atom 11))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot11 (σ : ℕ → K) :
    (velocity 11).eval σ=(σ 15) := by
  rw [show velocity 11 = (.mul (.lit (1)) (.atom 15)) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot12 (σ : ℕ → K) :
    (velocity 12).eval σ=(σ 16) := by
  rw [show velocity 12 = (.mul (.lit (1)) (.atom 16)) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot13 (σ : ℕ → K) :
    (velocity 13).eval σ=(σ 12)*(σ 13) - 2*(σ 2)*(σ 0)*(σ 14)*(σ 13)^2 + (σ 13)*(σ 10) - 2*(σ 13) := by
  rw [show velocity 13 = (.add (.add (.mul (.mul (.lit (-2)) (.atom 0)) (.mul (.atom 2) (.mul (powHW1j (.atom 13) 2) (.atom 14))))
    (.mul (.lit (1)) (.mul (.atom 10) (.atom 13))))
    (.add (.mul (.lit (1)) (.mul (.atom 12) (.atom 13)))
    (.mul (.lit (-2)) (.atom 13)))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot14 (σ : ℕ → K) :
    (velocity 14).eval σ=-(σ 14)*(σ 10) + 4*(σ 14) := by
  rw [show velocity 14 = (.add (.mul (.lit (-1)) (.mul (.atom 10) (.atom 14)))
    (.mul (.lit (4)) (.atom 14))) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

theorem velocitySlot16 (σ : ℕ → K) :
    (velocity 16).eval σ=(σ 17) := by
  rw [show velocity 16 = (.mul (.lit (1)) (.atom 17)) from rfl]
  simp only [powHW1j_eval,lit_evalHW1j,atom_evalHW1j,
    mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_neg]
  <;> ring

end QSR.Integration.Ord.AxisField.Lower.OriginAS
