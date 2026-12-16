import HigherAE
import TrialAE
import Project0w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace ConstAE
open FaceZ





open SmallAB EqualAD

variable {w x d t : ResidueField O} {Z α : ℂ} {co : ConstantsIn O} {r : Remaining}

theorem select (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (sk : Reduces O (k h)⁻¹ 0) (h0 : ConstantEnd h r co w x d t Z)
    (p : Outcome m r co w x d Z α) : Z= -1 ∧ α=2/3 := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb : (m.b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  obtain ⟨re,rf,rj,ro⟩ := torqueJets g h0 p
  have z := Fast0w.fullRed r rows g co sk h0.rw h0.rx h0.dx re h0.rt rf rj ro
  exact trial h0.tr na nb p.hp p.hq p.hr h0.rel p.hx p.hd rfl rfl rfl rfl p.cases z

theorem actual (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (prev : EndsW1o h)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) (g : TangentT1 h O)
    (co : ConstantsIn O) {t : ResidueField O}
    (rt : Reduces O (torque h/k h) t) (nt : t≠0) :
    ∃ w x d : ResidueField O, ConstantEnd h r co w x d t (-1) ∧ Outcome m r co w x d (-1) (2/3) := by
  obtain ⟨w,x,d,Z,h0⟩ := EqualAD.actual r rows tw sel prev base st g co rt nt
  obtain ⟨α,p⟩ := restrict g h0
  obtain ⟨u,v⟩ := select r rows g st h0 p
  subst Z
  subst α
  exact ⟨w,x,d,h0,p⟩

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
