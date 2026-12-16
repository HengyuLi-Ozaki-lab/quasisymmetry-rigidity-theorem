import Plain0bb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CommonBA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT CommonTR CommonTQ Labels0au
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {r : Remaining} {v U x t : ℕ→ResidueField O}

theorem realSlot (co : ConstantsIn O) (r : Remaining) (v U x t : ℕ→ResidueField O)
    (i : ℕ) (pi : i<15 ∨ i=16) :
    CommonTR.slot (CommonTQ.labels co m r) v U x t (putConstant co (extraF m r:ℂ)) i ∈
      ((putConstant co).comp Complex.ofRealHom).fieldRange := by
  have a (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 16) :
      CommonTQ.labels co m r j∈((putConstant co).comp Complex.ofRealHom).fieldRange := by
    refine ⟨Taylor0av.consts m r j, ?_⟩
    interval_cases j <;> rfl
  rcases pi with hi|rfl
  · rw [CommonTR.slot]
    split
    · exact a 2 (by decide) (by decide)
    · split
      · exact a 4 (by decide) (by decide)
      · split
        · exact a 3 (by decide) (by decide)
        · exact a (i+2) (by omega) (by omega)
  · exact ⟨extraF m r,rfl⟩

theorem readForce (co : ConstantsIn O) (dead : forceW0m m r=0) (v U x t : ℕ→ResidueField O) :
    ev (CommonTR.slot (CommonTQ.labels co m r) v U x t (putConstant co (extraF m r:ℂ)))
      CommonTR.hit=0 := by
  let φ := (putConstant co).comp Complex.ofRealHom
  have e := congrArg φ dead
  unfold forceW0m gForceW0m at e
  simp only [map_pow,map_mul,map_add,map_sub,map_zero,map_neg,map_ofNat] at e
  change (φ m.a)^2 * (φ m.a * (φ (r.p₂ 1) *
    (-108 + (-72*φ (r.p₂ 0)+ -9*(φ m.lam*φ m.b))) +
    (-216*φ (r.m₂ 1)+72*φ (r.f₃ 1))) +
    (-72*(φ m.b*φ (r.f₃ 3)) + 90*φ m.b*(φ (r.p₂ 1)*φ (r.p₂ 2)))) = 0
  linear_combination e

theorem readQuad {F : Type} [_root_.Field F] [CharZero F] {σ : ℕ→F}
    (sq : (σ 15)^2= -119795/3711) : ev σ CommonTR.quad=0 := by
  change (3711*(σ 15)^2+119795)/3711=0
  rw [sq]
  norm_num

end QSR.Integration.Ord.AxisField.Lower.CommonBA
