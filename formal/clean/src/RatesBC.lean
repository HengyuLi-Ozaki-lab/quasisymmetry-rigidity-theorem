import PinBC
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

variable {z U₀ Z₀ K₁ P₀ c₀ h₁ : K}
variable {a₀ R₀ S₀ k₀ H : ResidueField O}

theorem byRates (co : ConstantsIn O) (g : Tangent69 h O η)
    (mz : z∈intrinsic h) (mu : U₀∈intrinsic h) (ms : Z₀∈intrinsic h)
    (mk : K₁∈intrinsic h) (mc : c₀∈intrinsic h)
    (rp : Reduces O P₀ (-2)) (rz : Reduces O z 2)
    (ru : Reduces O U₀ 0) (rs : Reduces O Z₀ 0) (rk : Reduces O K₁ 0)
    (rc : Reduces O c₀ c) (rh : Reduces O h₁ H) (nh : H≠0)
    (de : δ η= -P₀)
    (hb : Bx z*U₀+By z*(Z₀+4*U₀)=16*η*c₀)
    (ra : Reduces O ((η*δ z-(2-z)*z)/η) a₀)
    (rR : Reduces O ((η*δ U₀-Z₀-(z-2)*K₁)/η) R₀)
    (rS : Reduces O ((η*δ Z₀+2*z*U₀+(z+2)*Z₀-4*K₁)/η) S₀)
    (rk₁ : Reduces O ((η*δ K₁-(4*K₁+(z-2)*h₁))/η) k₀) :
    Pinned h O η z a₀ c R₀ S₀ k₀ H := by
  have n2 := ofNat_mem (intrinsic h) 2
  have mp : P₀∈intrinsic h := by
    rw [show P₀= -δ η by rw [de,neg_neg]]
    exact neg_mem (intrinsic_stable h _ g.inside)
  have ma : (η*δ z-(2-z)*z)/η∈intrinsic h :=
    div_mem (sub_mem (mul_mem g.inside (intrinsic_stable h _ mz))
      (mul_mem (sub_mem n2 mz) mz)) g.inside
  have mR : (η*δ U₀-Z₀-(z-2)*K₁)/η∈intrinsic h :=
    div_mem (sub_mem (sub_mem (mul_mem g.inside (intrinsic_stable h _ mu)) ms)
      (mul_mem (sub_mem mz n2) mk)) g.inside
  have mS : (η*δ Z₀+2*z*U₀+(z+2)*Z₀-4*K₁)/η∈intrinsic h :=
    div_mem (sub_mem (add_mem (add_mem (mul_mem g.inside (intrinsic_stable h _ ms))
      (mul_mem (mul_mem n2 mz) mu)) (mul_mem (add_mem mz n2) ms))
      (mul_mem (ofNat_mem _ 4) mk)) g.inside
  refine pin co g mp mz mu ms mk mc ma mR mS rp rz ru rs rk rc ra rR rS rh rk₁ nh de ?_ hb ?_ ?_ ?_
  all_goals rw [mul_div_cancel₀ _ g.ne]; ring

end QSR.Integration.Ord.AxisField.Lower.PivotBC
