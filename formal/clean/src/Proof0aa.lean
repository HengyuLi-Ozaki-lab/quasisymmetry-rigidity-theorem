import Split0aa
import Fit0aa

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y

open Static0z

theorem strong (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : StrongEnd h O) : StrongLabels m r := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨out,bad,mw⟩ := s
  obtain ⟨_,R,g,t⟩ := (ends O co out).resolve_left (fun p => bad p.1)
  have mv : MovingW0j h O (X h)⁻¹ R := ⟨g,mw⟩
  have ok : X h/k h∈O := (t.resolve_right (fun q => q.1 mw)).2.1
  obtain ⟨iv,eq,d,md,sq⟩ := boundedN1p r rows mv ok
  subst R
  obtain ⟨gn,head⟩ := common_checkedT1 r rows expansionFastT1 QSR.Integration.closedY O 1 mv ok
  obtain ⟨w,rw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
  have hp := head co w rw
  have pr := (endpointW0r h r rows ends co out bad mw gn rw hp).1
  have it : torque h∈O := torsionN1p co mv.st iv
  obtain ⟨t,rt⟩ : ∃ t, Reduces O (torque h) t := ⟨_,Reduces.self (⟨_,it⟩:O)⟩
  obtain ⟨s,rs⟩ : ∃ s, Reduces O (δ (torque h)/(X h)⁻¹) s :=
    ⟨_,Reduces.self (⟨_,torque_fit mv ok gn⟩:O)⟩
  obtain ⟨c,rc,rb⟩ := leading mv gn
  obtain ⟨d2,d3,d4⟩ := jets mv rc
  obtain ⟨t2,t3⟩ := torque_jets mv rs
  have sc := fit_scaled h r mv (physicalT1 r rows mv ok) it rc rb rs
  have rd := grid_read h r co rw rt rb rc d2 d3 d4 rs t2 t3
  have z := rd.unique (vanish_refined r rows mv ok sc)
  rw [map_mul] at hp
  exact split_real ((putConstant co).comp Complex.ofRealHom) pr hp z

def Rule (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → StrongEnd h O →
    StrongLabels m r ∧ (Static m r → diff m r=1 ∧ tag m r= -10 ∧ m.b*m.lam= -70/3)

theorem rule (rows : FieldRows h r) (ends : EndsW0j h) : Rule h r := by
  intro O co s
  have p := (physical_end r rows ends co s.1 s.2.1 s.2.2).2.1.1
  have z := strong rows ends co s
  exact ⟨z,mixed p z⟩
end QSR.Integration.Ord.AxisField.Lower.Strong0aa
