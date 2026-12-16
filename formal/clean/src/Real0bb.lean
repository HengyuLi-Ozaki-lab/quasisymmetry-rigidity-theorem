import Slots0bb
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

theorem thirdFacts (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (ik : k h∉O) (iw : W h∉O) (ix : X h/k h∈O)
    (xi : Bound0y.tag m r= -169/2) :
    ∃ σ : ℕ→ResidueField O, CommonTR.Facts σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dead := (CommonTK.labels r rows ends co ik iw ix).1
  obtain ⟨χ,η,z⟩ := CommonTL.scene r rows ends co ik iw ix
  have sz : χ= -57904/3711 ∧ η^2= -119795/3711 := by
    rcases z.law with ⟨_,_,c⟩|⟨_,_,c⟩|⟨a,b,_⟩
    · rw [xi] at c
      norm_num at c
    · rw [xi] at c
      norm_num at c
    · exact ⟨a,b⟩
  obtain ⟨v,U,x,t,tt⟩ := CommonTQ.choose z rows
  have g : CommonTQ.Laws (CommonTQ.labels co m r) v U x t (putConstant co (extraF m r:ℂ))
      (putConstant co χ) (putConstant co η) := tt.laws z rows dead
  rw [sz.1,map_div₀,map_neg,map_ofNat,map_ofNat] at g
  let φ := (putConstant co).comp Complex.ofRealHom
  let σ := CommonTR.slot (CommonTQ.labels co m r) v U x t (putConstant co (extraF m r:ℂ))
  have sq : (σ 15)^2= -119795/3711 := by
    change (t 0)^2= -119795/3711
    rw [g.t0,← map_pow,sz.2,map_div₀,map_neg,map_ofNat,map_ofNat]
  have na : CommonTQ.labels co m r 2≠0 := (map_ne_zero φ).mpr m.a_ne
  have nb : CommonTQ.labels co m r 3≠0 :=
    (map_ne_zero φ).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  exact ⟨σ,mul_ne_zero na nb,CommonTR.getRows g na nb (CommonTR.base σ),
    readForce co dead v U x t,readQuad sq,
    separate φ (realSlot co r v U x t) sq⟩

end QSR.Integration.Ord.AxisField.Lower.CommonBA
