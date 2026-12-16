import LockedStc
import UseStc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong
variable {e : K} {σ : ℕ → K}

theorem delay (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : StrongEnd h O) :
    -14*(tag m r)^2-88*tag m r+2200-384*Label0z.M m r=
      120*m.b*StrongRead.torsion m r*(tag m r-12) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have lab := strong rows ends co s
  have pr := (Time0s.physical_end r rows ends co s.1 s.2.1 s.2.2).2.1.1
  obtain ⟨w,A⟩ := atPole rows ends co s
  have mv := A.mv
  have rt := StrongRead.specialize rows ends co s
  obtain ⟨y,rs⟩ := StationaryStrong.datum (torque_fit mv A.cv A.gn)
  obtain ⟨c,rc,rb⟩ := Strong0aa.leading mv A.gn
  obtain ⟨d2,d3,d4⟩ := jets mv rc
  obtain ⟨t2,t3⟩ := torque_jets mv rs
  have sc := fit_scaled h r mv (physicalT1 r rows mv A.cv) A.iv rc rb rs
  have rd := grid_low (D3:=dx3 h (X h)⁻¹) (D4:=dx4 h (X h)⁻¹)
    h r co A.rw rt rb rc d2 rs t2 t3
  have eq := read r rows mv A.cv sc
  rw [fitted,grid_high] at eq
  have rel := use_projection A (coef0 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) (coef1 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) (coef2 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) (coef3 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) (coef4 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) (coef5 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) rt rd eq
  have sq := A.sq
  rw [map_mul] at sq
  exact relation lab (restrict ((putConstant co).comp Complex.ofRealHom) pr lab sq rel)

end QSR.Integration.Ord.AxisField.Lower.Delay
