import PinnedBC
import DefsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PivotBC
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV

variable {z P₀ a V W : K}
variable {a₀ H t₀ : ResidueField O}

theorem divide (g : Tangent69 h O η)
    (mz : z∈intrinsic h)
    (eq : (z-2)*V=η*W)
    (rv : Reduces O V H) (nw : H≠0) (rw' : Reduces O W t₀)
    (mv : η*δ ((z-2)/η)=(P₀-z)*((z-2)/η)+a)
    (rp : Reduces O P₀ (-2)) (rz : Reduces O z 2) (ra : Reduces O a a₀) :
    ∃ Y, Reduces O ((z-2)/η) Y ∧ Pair74 h O η 1 Y (-4*Y+a₀) ∧ H*Y=t₀ := by
  have nv := rv.nonzero nw
  have m : (z-2)/η∈intrinsic h := div_mem (sub_mem mz (ofNat_mem _ 2)) g.inside
  have y := rw'.div rv nw
  have eu : (z-2)/η=W/V := by
    rw [div_eq_div_iff g.ne nv]
    exact eq.trans (mul_comm η W)
  rw [←eu] at y
  refine ⟨t₀/H,y,⟨_,m,by rw [one_mul]; exact y,?_⟩,mul_div_cancel₀ _ nw⟩
  rw [one_mul,mv]
  have rd := ((rp.sub rz).mul y).add ra
  rw [show (-2 : ResidueField O)-2= -4 by ring] at rd
  exact rd

end QSR.Integration.Ord.AxisField.Lower.PivotBC
