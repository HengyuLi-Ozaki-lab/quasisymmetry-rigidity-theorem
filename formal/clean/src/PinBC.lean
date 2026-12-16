import ReadBC
import DivideBC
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

variable {z U₀ Z₀ K₁ P₀ c₀ a R S h₁ k₁ : K}
variable {a₀ R₀ S₀ k₀ H : ResidueField O}

theorem pin (co : ConstantsIn O) (g : Tangent69 h O η)
    (mp : P₀∈intrinsic h) (mz : z∈intrinsic h) (mu : U₀∈intrinsic h)
    (ms : Z₀∈intrinsic h) (mk : K₁∈intrinsic h)
    (mc : c₀∈intrinsic h) (ma : a∈intrinsic h) (mR : R∈intrinsic h) (mS : S∈intrinsic h)
    (rp : Reduces O P₀ (-2)) (rz : Reduces O z 2)
    (ru : Reduces O U₀ 0) (rs : Reduces O Z₀ 0) (rk : Reduces O K₁ 0)
    (rc : Reduces O c₀ c) (ra : Reduces O a a₀)
    (rR : Reduces O R R₀) (rS : Reduces O S S₀) (rh : Reduces O h₁ H)
    (rk₁ : Reduces O k₁ k₀) (nh : H≠0)
    (de : δ η= -P₀) (dz : η*δ z=z*(2-z)+η*a)
    (hb : Bx z*U₀+By z*(Z₀+4*U₀)=16*η*c₀)
    (du : η*δ U₀=Z₀+(z-2)*K₁+η*R)
    (ds : η*δ Z₀= -2*z*U₀-(z+2)*Z₀+4*K₁+η*S)
    (dk : η*δ K₁=4*K₁+(z-2)*h₁+η*k₁) :
    Pinned h O η z a₀ c R₀ S₀ k₀ H := by
  have four : Reduces O 4 4 := by simpa using num O 4
  have nine : Reduces O 9 9 := by simpa using num O 9
  have eb := fromB hb
  have ek := shift de dz eb du ds
  have main := eliminate de dz eb ek du dk
  obtain ⟨mr,rr⟩ := trim co mz mu ms rz ru rs
  obtain ⟨re,dre⟩ := vanish co g mz mu ms mk mr rz ru rs rk rr
  obtain ⟨c₁,d,d₁,pc,hd,pd,rd,drd⟩ := derive co g mp mc ma mr mS mR rp rc ra rr rS rR
  have rv := (((rh.sub (nine.mul rk)).sub (nine.mul rr)).sub dre).add ((rz.add four).mul re)
  simp only [mul_zero, sub_zero, add_zero] at rv
  have rhs := (((((drd.sub ((rp.add four).mul rd)).add (ra.mul re)).sub rk₁).add
    (nine.mul rR)).add (nine.mul rc))
  obtain ⟨Y,ry,py,last⟩ := divide g mz main rv nh rhs (rate g.ne de dz) rp rz ra
  exact ⟨Y,c₁,d,d₁,ry,py,pc,hd,pd,last.trans (by ring)⟩

end QSR.Integration.Ord.AxisField.Lower.PivotBC
